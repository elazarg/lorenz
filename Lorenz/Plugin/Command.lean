import Lorenz.Owner.Export
import Lorenz.Plugin.Pipeline.Source
import Lorenz.Plugin.Pipeline.Search
import Lorenz.Plugin.Pipeline.Meter
import Lorenz.Plugin.Pipeline.Usage
import Lorenz.Plugin.Search
import Lorenz.Plugin.Lookup.Source
import Lorenz.Plugin.Lookup.Usage
import Lorenz.Plugin.Lookup.Tally
import Lorenz.Plugin.Delivery.Meter
import Lorenz.Plugin.Denial
import Lorenz.Wasm.Command

/-! Frontend for source execution, compilation and independent binary replay. -/
namespace Lorenz.Plugin.Command
open Wasm

private def authorize (caps : Option Store.Spending) (grant : Nat) : Except String Unit := do
  let some limits := caps | return
  let allowed := (limits.lookup "Calls").getD 0
  unless grant ≤ allowed do throw s!"Calls needs {grant}, --allow supplies {allowed}"

private def csv (ns : List Nat) := String.intercalate "," (ns.map toString)

private def destinationText (ports : Ports) :=
  if ports == {} then "" else s!" ports={String.intercalate "," ports.names}"

private def single (ports : Ports) (e : Entry) :=
  let k := e.provider.readers.length
  let inputs := if k == 1 then "" else s!"readers={k} "
  let work := if e.provider.stepRates.isSome then s!"{e.provider.formula} + 4" else toString e.work
  let room := if k == 1 && e.provider.widthRates.isNone then toString e.room
    else s!"sum(lengths) + ({e.provider.widthFormula})"
  let key := if k == 1 || (e.provider.stepRates.isSome && e.provider.widthRates.isSome)
    then "" else " n=max(lengths)"
  let labels := if e.provider.stepRates.isSome || e.provider.widthRates.isSome then
    s!" lengths=({String.intercalate "," e.provider.readers})" else ""
  let capacities := if e.caps.isEmpty then "" else s!" capacities=({csv e.caps})"
  s!"plugin {e.provider.name} {inputs}input<={e.limit} words={e.provider.params.length} " ++
    s!"steps<={work} cells<={room} frames<=1 Calls<={ports.count}{key}{labels}{capacities}{destinationText ports}"

private def stages : Pipeline → List Entry
  | .last e => [e]
  | .more e t => e :: stages t

private def externalReaders : Pipeline → List String
  | .last e => e.provider.readers
  | .more e t => e.provider.readers ++ (externalReaders t).drop 1

/-- Pass the quoted width to the next stage as its first length, just
as in `Pipeline.amounts`. The final output is public. -/
private def widths : Pipeline → List Nat → List Word → List Nat
  | .last _, _, _ => []
  | .more e t, ns, args =>
    let n := e.provider.readers.length
    let w := e.handoffWidth (ns.take n) args
    w :: widths t (w :: ns.drop n) (args.drop e.provider.params.length)

/-- A host supplies just the external readers and words in stage order.
Each later stage receives its first reader from the preceding stage. -/
private structure Host where
  name : String
  readers : Nat
  params : Nat
  limit : Nat
  capacities : List (String × Nat)
  usesWords : Bool
  quote : List Nat → List Word → Budget
  admitted : List Nat → List Word → Budget → Bool
  run : Stream.Readers → List Word → Budget → Nat → (List Word → Bool) → Outcome
  usage : Stream.Readers → List Word → Budget → Nat → Usage
  intermediate : List Nat → List Word → List Nat
  ports : Ports
  query : Option (Lookup.Spec × Pipeline)

private def Host.lookup (e : Host) := e.query.map Prod.fst

private def Host.calls (e : Host) :=
  match e.lookup with
  | none => e.ports.count
  | some s => s.calls e.ports

private def Host.callsAt (e : Host) (ns : List Nat) (priced : List Word) :=
  match e.query with
  | none => e.ports.count
  | some (s,c) => (s.forRequest c ns priced).calls e.ports

private def host (ports : Ports) (lookup : Option Lookup.Spec) : Entry ⊕ Pipeline → Host
  | .inl e => ⟨e.provider.name, e.provider.readers.length, e.provider.params.length, e.limit,
      e.provider.readers.zip e.caps, false, (fun ns _ => e.quote ns), (fun ns _ => e.admitted ns),
      e.run, e.usage, (fun _ _ => []), ports, none⟩
  | .inr c => ⟨String.intercalate " then " ((stages c).map (·.provider.name)), c.readers, c.params,
      c.limit, (externalReaders c).zip c.caps, (stages c).any (·.wordIndex.isSome), c.quote, c.admitted,
      c.run, c.usage, widths c, ports, lookup.map (·,c)⟩

/-- Without a scalar width cap no scalar value affects either reserve,
even when the next stage reads an intermediate length. -/
private theorem unbound (c : Pipeline) (free : (stages c).any (·.wordIndex.isSome) = false)
    (ns : List Nat) (xs ys : List Word) : c.amounts ns xs = c.amounts ns ys := by
  induction c generalizing ns xs ys with
  | last e =>
    simp [stages] at free
    simp [Pipeline.amounts,Entry.handoffWidth,free]
  | more e t ih =>
    simp [stages] at free
    have width : e.handoffWidth (ns.take e.provider.readers.length) xs =
        e.handoffWidth (ns.take e.provider.readers.length) ys := by
      simp [Entry.handoffWidth,free.1]
    simp only [Pipeline.amounts,width]
    rw [ih (by simpa using free.2) _ (xs.drop _) (ys.drop _)]

/-- A host can use just the three quoted numbers to decide whether
to stage the payload. The request has the certified lengths and any
scalar arguments that contributed to pricing. -/
private theorem admission (ports : Ports) (lookup : Option Lookup.Spec)
    (client : Entry ⊕ Pipeline) (ns : List Nat) (args : List Word)
    (values : Option (List Word)) (grant : Budget)
    (fits : match client with
      | .inl e => Within ns e.limit e.caps
      | .inr c => Within ns c.limit c.caps)
    (bound : values = some args ∨ (host ports lookup client).usesWords = false) :
    let h := host ports lookup client
    let q := h.quote ns (values.getD [])
    h.admitted ns args grant = true ↔
      q.steps ≤ grant.steps ∧ q.cells ≤ grant.cells ∧ q.frames ≤ grant.frames := by
  cases client with
  | inl e =>
    change Within ns e.limit e.caps at fits
    simp only [host,Entry.admitted,ite_eq_left fits,decide_eq_true_eq]
  | inr c =>
    change Within ns c.limit c.caps at fits
    have same : c.quote ns args = c.quote ns (values.getD []) := by
      rcases bound with h | h
      · rw [h]; rfl
      · unfold Pipeline.quote
        rw [unbound c h ns args (values.getD [])]
    simp only [host,Pipeline.admitted,ite_eq_left fits,decide_eq_true_eq,same]

private def price (e : Host) (ns : List Nat) (args : List Word) :=
  let b := e.quote ns args
  let extra := match e.intermediate ns args with
    | [] => ""
    | ws => s!" intermediate<={csv ws}"
  s!"steps<={b.steps} cells<={b.cells} frames<={b.frames} Calls<={e.callsAt ns args}{extra}"

private def stage (e : Entry) :=
  let f := e.provider
  let narrow := e.wordIndex.map (fun i => s!" width<=arg({i})") |>.getD ""
  let key := if f.stepRates.isSome && f.widthRates.isSome then "" else " n=max(lengths)"
  s!"{f.name} lengths=({String.intercalate "," f.readers}) words=({String.intercalate "," f.params}) " ++
    s!"pass_steps<={f.formula} width<={f.widthFormula}{key}{narrow}"

private def summary (ports : Ports) (lookup : Option Lookup.Spec) : Entry ⊕ Pipeline → String
  | .inl e => single ports e
  | .inr c =>
    let e := host ports lookup (.inr c)
    let maxima := if c.caps.isEmpty then List.replicate e.readers e.limit else c.caps
    let maxPrice := price e maxima []
    let capacities := if c.caps.isEmpty then "" else s!" capacities=({csv c.caps})"
    let query := match lookup with
      | none => []
      | some s => [s!"lookup {s.name} stride {s.stride} key {s.key} into {s.slot} upto {s.limit}"]
    let rest := (stages c).tail.map fun f =>
      s!"then {stage f} intermediate={f.provider.readers.headD ""}"
    s!"plugin {e.name} readers={e.readers} input<={e.limit} words={e.params} {maxPrice}{capacities}{destinationText ports}\n" ++
      String.intercalate "\n" (s!"first {stage c.first}" :: query ++ rest)

/-- One byte offset per private handoff, in issue order. A later
handoff may reuse the storage of an earlier one. -/
private def offsets : Pipeline.Route → List Nat
  | .last _ => []
  | .more a t => 4 * a.plan.scratch :: offsets t

/-- Use the layout and meter of the checked selection. The gate alone
can account for a denial before staging any payload. -/
private structure Build where
  gate : Plan
  saves : Batches
  tally : Lookup.Host → Stream.Readers → List Word → Word → Word → Word → Word → Cost
  bytes : ByteArray
  bill : Bill
  opsAt : List Nat → Nat
  scratch : Nat
  layoutDetail : String
  packing : Packing

/-- Byte offsets at which to stage the external readers and the end of
    their reservation before any alignment padding. The result of a
    pipeline may start past this boundary in the second buffer. -/
private def Build.readerOffsets (a : Build) : List Nat :=
  ((List.range a.gate.readers).map (fun r => a.packing.offset (a.gate.base r))) ++
    [a.packing.offset a.gate.scratch]

private theorem Build.readerOffset (a : Build) (r : Nat) (h : r < a.gate.readers) :
    a.readerOffsets[r]? = some (a.packing.offset (a.gate.base r)) := by
  simp [readerOffsets,List.getElem?_append_left,h]

private def select (ports : Ports) (lookup : Option Lookup.Spec) (client : Entry ⊕ Pipeline) (req : Wasm.Request) (ns : List Nat)
    (ops : Option Nat) (input : Option ByteArray) (extra : List Proposal) (priced : List Word := [])
    (packing : Packing := .words) :
    Except String Build := do
  match client with
  | .inl e =>
    let a ← Plugin.selectPorts ports packing e req ns ops input extra
    let p := a.checked.plan
    let suffix := match packing with
      | .words => ""
      | .bytes => " element_bytes=1"
      | .byteInput => " input_element_bytes=1 output_element_bytes=4"
    return ⟨p, {}, fun _ => p.tally, a.bytes, a.bill, a.opsAt,
      packing.scratch p, suffix, packing⟩
  | .inr c =>
    if let some flag := packing.flag then throw s!"{flag} requires a single-stage plugin"
    let a ← Pipeline.selectPorts ports c req ns ops input extra priced lookup
    let m := a.checked.image
    let extra := match offsets m.route with
      | [] => ""
      | xs => s!" intermediate_offset={csv xs}"
    let tally := fun replies => match lookup with
      | none => m.tally
      | some s => Lookup.tally s replies m
    return ⟨m.gate, m.saves, tally, a.bytes, a.bill, (fun sizes => a.opsAt sizes priced),
      4 * m.last.scratch, extra ++ " guest_frames=2", .words⟩

private def status : Nat → String
  | 0 => "denied"
  | 1 => "invalid"
  | 2 => "exhausted"
  | 3 => "refused"
  | 5 => "missing"
  | _ => "accepted"

private structure Request where
  steps : Word
  cells : Word
  frames : Word
  calls : Word
  words : List Word
  decline : List String
  lookup : Lookup.Host

/-- The simulator observes a fixed snapshot. Absence of a key means
missing, including when no table was supplied. -/
private def replies (e : Host) (rest : List String) : Except String (List String × Lookup.Host) := do
  let (before,tail) := rest.span (· != "--lookup")
  let _ :: args := tail | return (rest,fun _ => .missing)
  unless e.lookup.isSome do throw "--lookup requires a typed lookup in the plugin"
  let table :: after := args | throw "expected KEY=VALUE,... after --lookup"
  if after.contains "--lookup" then throw "duplicate --lookup"
  let mut rows : List (Word × Lookup.Reply) := []
  for item in table.splitOn "," do
    let [key,value] := item.splitOn "=" | throw "expected KEY=VALUE,... after --lookup"
    let k ← CLI.parseWord key
    if (rows.lookup k).isSome then throw s!"duplicate lookup key {k.toNat}"
    let r ← match value with
      | "missing" => pure Lookup.Reply.missing
      | "abort" => pure Lookup.Reply.abort
      | _ => pure (Lookup.Reply.found (← CLI.parseWord value))
    rows := (k,r) :: rows
  return (before ++ after,fun key => (rows.lookup key).getD .missing)

private def request (e : Host) (args : List String) (caps : Option Store.Spending) :
    Except String Request := do
  let work :: space :: depth :: grant :: rest := args
    | throw "expected STEPS CELLS FRAMES CALLS [WORD ...] [--refuse] after plugin input"
  let steps ← CLI.parseWord work
  let cells ← CLI.parseWord space
  let frames ← CLI.parseWord depth
  let calls ← CLI.parseWord grant
  authorize caps calls.toNat
  let (rest,lookup) ← replies e rest
  let (before,opts) := rest.span (· != "--decline")
  let (raw,decline) ← match opts with
    | [] => pure (rest.erase "--refuse", if rest.contains "--refuse" then e.ports.names else [])
    | _ :: csv :: after => do
      let names := csv.splitOn ","
      unless names.Nodup && names.all e.ports.names.contains do
        throw "--decline requires distinct publication port names"
      pure (before ++ after,names)
    | _ => throw "expected CSV after --decline"
  let words ← raw.mapM CLI.parseWord
  unless words.length == e.params do
    throw s!"expected {e.params} word arguments"
  return ⟨steps,cells,frames,calls,words,decline,lookup⟩

private def report (e : Host) (receipt : Lookup.Receipt) (calls : Word) :=
  let r := receipt.publication
  let payload := match r.sent with
    | none => "none"
    | some out => CLI.words (.ofList out)
  let code := match r.status with
    | none => "aborted status=none"
    | some n => s!"{status n} status={n}"
  let log := if e.ports == {} && e.lookup.isNone then "" else
    let events := r.attempts.map fun a => a.port ++ "=" ++ match a.reply with
      | .accept => "accepted"
      | .refuse => "refused"
      | .abort => "aborted"
    s!" attempts=[{String.intercalate "," events}]"
  let queries := if e.lookup.isNone then "" else
    let seen := receipt.queries.map fun x => toString x.key.toNat ++ ":" ++ match x.reply with
      | .found v => toString v.toNat
      | .missing => "missing"
      | .abort => "aborted"
    s!" queries=[{String.intercalate "," seen}]"
  s!"{code} sent={payload} spent={receipt.spent} remaining={receipt.remaining calls.toNat}{queries}{log}"

private def details (first : String) (u : Usage) (m : Cost) :=
  let charge := s!"work={u.steps.peak} cells={u.cells.peak} frames={u.frames.peak}"
  s!"{first}\n{charge}\nops={m.ops} stack={m.stack} control={m.control}"

/-- Replay the specified bytes, or build the requested layout as in `compile`. -/
private def tracePlan (e : Host) (client : Entry ⊕ Pipeline) (trace : Bool) (input : Option ByteArray)
    (packing : Packing) : Except String (Option Build) := do
  unless trace do return none
  match select e.ports e.lookup client {} [] none input [] [] packing with
  | .ok build => return some build
  | .error why =>
    if input.isSome && client.isLeft && packing == .words then
      for k in [Packing.bytes,.byteInput] do
        if let .ok build := select e.ports e.lookup client {} [] none input [] [] k then
          return some build
    throw why

private def simulate (e : Host) (trace : Option Build) (rs : Stream.Readers) (q : Request) :
    Except String String := do
  let b := allowance q.steps q.cells q.frames
  if trace.any (·.packing.input == .byte) && e.admitted (sizes rs) q.words b then
    if rs.any (·.any (fun x => x.toNat > 255)) then throw "packed input must fit a byte"
  let answer : Delivery.Host :=
    fun port _ => if q.decline.contains port then .refuse else .accept
  let r : Lookup.Receipt := match e.query with
    | some (s,c) => Lookup.run s e.ports c rs q.words b q.calls.toNat q.lookup answer
    | none =>
      let first := e.run rs q.words b q.calls.toNat (Delivery.primary e.ports answer)
      ⟨[],Delivery.resume e.ports first q.calls.toNat answer⟩
  let line := report e r q.calls
  let some p := trace | return line
  let u := match e.query with
    | some (s,c) => Lookup.usage s e.ports c rs q.words b q.calls.toNat q.lookup answer
    | none => Delivery.extendUsage (e.usage rs q.words b q.calls.toNat) r.publication.extraSteps
  let fee := p.tally q.lookup rs q.words q.steps q.cells q.frames q.calls
  return details line u (Lookup.complete fee r)

/-- On denial there is no input to stage, even if the file exceeds
the guest's memory. The trace still includes the failed gate. -/
private def denied (e : Host) (trace : Option Build) (ns : List Nat) (q : Request) : Except String String := do
  let first := report e Lookup.denied q.calls
  let some p := trace | return first
  let env := Scalar.values (arguments ns q.words q.steps q.cells q.frames q.calls)
  let (some false,m) := Memory.gateMeter p.gate env p.saves | throw "source and guest admission gates disagree"
  return details first .zero m

inductive FileFormat where
  | bytes
  | u32le

namespace FileFormat

def flag : String → Option FileFormat
  | "--bytes" => some .bytes
  | "--u32le" => some .u32le
  | _ => none

private def reader : String → Option FileFormat
  | "--reader-bytes" => some .bytes
  | "--reader-u32le" => some .u32le
  | _ => none

def width : FileFormat → Nat
  | .bytes => 1
  | .u32le => 4

private def little (a b c d : UInt8) : Word :=
  BitVec.ofNat 32 (a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat)))

private theorem little_toNat (a b c d : UInt8) :
    (little a b c d).toNat = a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  rw [little, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Read a chunk of complete words directly from its bytes. -/
def decode (f : FileFormat) (data : ByteArray) : List Word :=
  match f with
  | .bytes => List.ofFn fun i : Fin data.size => BitVec.ofNat 32 data[i.val].toNat
  | .u32le => List.ofFn fun i : Fin (data.size / 4) =>
    little (data[4*i.val]'(by omega)) (data[4*i.val+1]'(by omega))
      (data[4*i.val+2]'(by omega)) (data[4*i.val+3]'(by omega))

@[simp] theorem length_decode (f : FileFormat) (data : ByteArray) :
    (f.decode data).length = data.size / f.width := by cases f <;> simp [decode, width]

theorem decode_u32le (data : ByteArray) (i : Nat) (h : i < data.size / 4) :
    ((u32le.decode data)[i]'(by simpa [width] using h)).toNat =
      (data[4*i]'(by omega)).toNat + 256*(data[4*i+1]'(by omega)).toNat +
      65536*(data[4*i+2]'(by omega)).toNat + 16777216*(data[4*i+3]'(by omega)).toNat := by
  simp only [decode, List.getElem_ofFn, little_toNat]

end FileFormat

/-- The ABI fixes the number and order of arrays. Require an explicit
marker for each additional one so lengths and grants cannot trade places. -/
private def inputs {α : Type} (e : Host) (first : α) (expected : String)
    (reader : String → String → Option α) (options : List String)
    (caps : Option Store.Spending) : Except String (List α × Request) := do
  let mut raw := [first]
  let mut rest := options
  for _ in [1:e.readers] do
    let msg := s!"expected {expected} for each additional input"
    let marker :: value :: more := rest | throw msg
    let some next := reader marker value | throw msg
    raw := next :: raw
    rest := more
  if rest.any (fun s => s == "--reader" || (FileFormat.reader s).isSome) then
    throw s!"expected {e.readers} input arrays"
  return (raw.reverse, ← request e rest caps)

private structure InputFile where
  path : System.FilePath
  format : FileFormat
  stat : IO.FS.Metadata

private def InputFile.length (f : InputFile) := f.stat.byteSize.toNat / f.format.width

private def InputFile.unchanged (f : InputFile) : IO Bool := do
  let now ← f.path.metadata
  return now.type == .file && now.byteSize == f.stat.byteSize && now.modified == f.stat.modified

/-- The chunk size is a multiple of both word widths. Read the declared
bytes, check for growth, then join the decoded chunks in linear time. -/
private def InputFile.read (f : InputFile) : IO (Option (List Word)) := do
  -- Earlier readers may take time to stage. Recheck this path before opening it.
  unless ← f.unchanged do return none
  IO.FS.withFile f.path .read fun h => do
    let size := f.stat.byteSize.toNat
    let block := 65536
    let mut chunks := []
    for pos in [:size:block] do
      let n := min (size - pos) block
      let data ← h.read n.toUSize
      if data.size != n then return none
      chunks := f.format.decode data :: chunks
    if (← h.read 1).size != 0 then return none
    unless ← f.unchanged do return none
    return some (chunks.foldl (fun out xs => xs ++ out) [])

/-- Check every file and the complete budget in words before reading
any payload. One incomplete word invalidates even a denied request. -/
private def files (e : Host) (trace : Option Build)
    (paths : List (System.FilePath × FileFormat)) (q : Request) : IO (Except String String) := do
  let mut files := []
  for (path,format) in paths do
    try
      let stat ← path.metadata
      if stat.type != .file then return .error "expected a regular plugin input file"
      if stat.byteSize.toNat % format.width != 0 then
        return .error "u32le plugin input byte length must be a multiple of 4"
      let f : InputFile := ⟨path,format,stat⟩
      if f.length ≥ 2^32 then return .error "plugin input length must fit in 32 bits"
      files := f :: files
    catch _ => return .error s!"cannot read plugin input '{path}'"
  files := files.reverse
  let ns := files.map InputFile.length
  unless e.admitted ns q.words (allowance q.steps q.cells q.frames) do
    return denied e trace ns q
  if trace.any (·.packing.input == .byte) && files.any (fun f => f.format.width != 1) then
    return .error "packed plugins require byte files"
  let mut rs := []
  for f in files do
    try
      let some words ← f.read | return .error "plugin input length changed or read was incomplete"
      rs := words :: rs
    catch _ => return .error s!"cannot read plugin input '{f.path}'"
  return simulate e trace rs.reverse q

def fileAny (client : Entry ⊕ Pipeline) (trace : Bool) (first : System.FilePath) (args : List String)
    (caps : Option Store.Spending) (input : Option ByteArray := none) (format : FileFormat := .bytes)
    (ports : Ports := {}) (lookup : Option Lookup.Spec := none) (packing : Packing := .words) :
    IO (Except String String) :=
  let e := host ports lookup client
  let parse := fun flag path => (FileFormat.reader flag).map (System.FilePath.mk path, ·)
  let paths := inputs e (first,format) "--reader-bytes or --reader-u32le" parse args caps
  match paths, tracePlan e client trace input packing with
  | .error msg, _ | _, .error msg => pure (.error msg)
  | .ok (raw,q), .ok plan => files e plan raw q

/-- Single-stream callers can keep supplying a parsed entry. -/
def file (e : Entry) (trace : Bool) (first : System.FilePath) (args : List String)
    (caps : Option Store.Spending) (input : Option ByteArray := none) (format : FileFormat := .bytes) :
    IO (Except String String) :=
  fileAny (.inl e) trace first args caps input format

private def quoteAt (e : Host) (ns : List Nat) (values : Option (List Word)) :
    Except String String := do
  unless ns.length == e.readers do
    throw s!"expected {e.readers} plugin input lengths"
  for size in ns, (name,cap) in e.capacities do
    unless size ≤ cap do throw s!"reader '{name}' length {size} exceeds plugin limit {cap}"
  let n := span ns
  unless n ≤ e.limit do throw s!"length exceeds plugin limit {e.limit}"
  let detail := if ns.length == 1 then "" else s!"lengths={ns} "
  let labels ← match values with
    | none => pure (if e.usesWords then " any-words" else "")
    | some args => do
      unless !args.isEmpty && args.length == e.params do
        throw s!"--words expects {e.params} word arguments and a nonempty list"
      pure s!" words=[{csv (args.map BitVec.toNat)}]"
  return s!"{detail}n={n}{labels} {price e ns (values.getD [])}"

def source (root : Modules.Project) (mode : String) (args : List String)
    (caps : Option Store.Spending) (input : Option ByteArray := none) (packing : Packing := .words) :
    Except String String := do
  let service ← Lookup.parse root
  let client := service.priced
  let e := host service.ports service.lookup client
  if mode == "run" || mode == "trace" then
    let csv :: rest := args | throw "expected INPUT_CSV, --bytes FILE or --u32le FILE"
    let parse := fun flag text => if flag == "--reader" then some text else none
    let (raw,q) ← inputs e csv "--reader" parse rest caps
    -- Preserve the scalar CSV limit. With positional capacities, validate
    -- every word and let the same gate as file input deny oversized readers.
    let limit := if e.capacities.isEmpty then max 4096 e.limit else 2^32 - 1
    let rs ← raw.mapM fun item => return (← CLI.parseArrayUpTo limit item).data
    return ← simulate e (← tracePlan e client (mode == "trace") input packing) rs q
  authorize caps e.calls
  if mode == "price" then
    let (sizes,tail) := args.span (· != "--words")
    let values ← match tail with
      | [] => pure none
      | ["--words",raw] => pure (some (← CLI.parseArray raw).data)
      | _ => throw "expected --words WORD_CSV after plugin lengths"
    let ns ← sizes.mapM (CLI.natural "input length")
    return s!"plugin {e.name} {← quoteAt e ns values}"
  unless args.isEmpty && (mode == "check" || mode == "portable" || mode == "interface") do
    throw "expected a plugin command"
  return summary e.ports e.lookup client

/-- Only these five fields vary across lengths of a checked installation. -/
private structure Price where
  source : Budget
  calls : Nat
  ops : Nat

private def priceAt (e : Host) (a : Build) (ns : List Nat) (ws : List Word) : Price :=
  ⟨e.quote ns ws, e.callsAt ns ws, a.opsAt ns⟩

private def Price.row (p : Price) : String :=
  "[" ++ csv [p.source.steps, p.source.cells, p.source.frames, p.calls, p.ops] ++ "]"

/-- Evaluate the existing prices without a host-side formula interpreter.
The checker has already validated the reader count, upper limit and
any word parameters. All smaller lengths fit the same input region. -/
private def table (e : Host) (a : Build) (n : Nat) (ws : List Word) : Array Price :=
  Array.ofFn fun i : Fin (n+1) => priceAt e a [i.val] ws

private theorem table_get (e : Host) (a : Build) (n : Nat) (ws : List Word) (i : Nat) (h : i ≤ n) :
    (table e a n ws)[i]? = some (priceAt e a [i] ws) := by
  simp [table, Nat.lt_succ_of_le h]

/-- Machine-readable limits for exactly the submitted bytes and lengths.
Only identifiers, fixed field names and natural numbers enter this format. Keep the
standalone checker independent of Lean's elaboration libraries. -/
private def quoteJson (e : Host) (client : Entry ⊕ Pipeline) (a : Build) (ns : List Nat)
    (values : Option (List Word)) (owner : Option (Owner.Format × Owner.Origin)) : String :=
  let ports := e.ports
  let p := priceAt e a ns (values.getD [])
  let src := p.source
  let denied := a.gate.denialOps a.saves
  let depth := match client with | .inl _ => 1 | .inr _ => 2
  let fields := fun (items : List (String × Nat)) =>
    String.intercalate "," (items.map fun (name,n) => "\"" ++ name ++ "\":" ++ toString n)
  let source := fields [("steps",src.steps),("cells",src.cells),("frames",src.frames),("calls",p.calls)]
  let guest := fields [("ops",p.ops),("frames",depth),("pages",a.bill.pages),
    ("bytes",a.bill.bytes),("locals",a.bill.locals),("stack",a.bill.stack),("control",a.bill.control)]
  let denial := fields [("steps",denied.steps),("cells",denied.cells),("frames",denied.frames)]
  let header := match values with
    | none => "\"schema\":\"lorenz.plugin.v1\""
    | some ws => "\"schema\":\"lorenz.plugin.v2\",\"words\":[" ++ csv (ws.map BitVec.toNat) ++ "]"
  let abi := match owner with
    | none => ""
    | some (kind,origin) =>
      let spare := match origin with
        | .fresh => ""
        | .resume n => ",\"ownerMaxSpare\":" ++ toString n
      let limit := if kind == .extend then ",\"ownerLimit\":" ++ toString e.limit else ""
      ",\"ownerABI\":\"" ++ kind.name ++ "\"" ++ limit ++ spare
  let memory := match a.packing with
    | .words => ""
    | .bytes => ",\"elementBytes\":1"
    | .byteInput => ",\"inputElementBytes\":1,\"outputElementBytes\":4"
  let routes := if ports == {} then "" else
    ",\"ports\":[\"" ++ String.intercalate "\",\"" ports.names ++ "\"]"
  let lookup := match e.lookup with
    | none => ""
    | some s => ",\"lookup\":{\"name\":\"" ++ s.name ++ "\"," ++
      fields [("stride",s.stride),("key",s.key),("slot",s.slot),("limit",s.limit)] ++ "}"
  let layout := ",\"layout\":{\"readerOffsets\":[" ++ csv a.readerOffsets ++
    "],\"scratch\":" ++ toString a.scratch ++ "}"
  "{" ++ header ++ abi ++ memory ++ layout ++ routes ++ lookup ++ ",\"wordCount\":" ++ toString e.params ++ ",\"lengths\":[" ++
    csv ns ++ "],\"source\":{" ++ source ++
    "},\"guest\":{" ++ guest ++ ",\"denialOps\":{" ++ denial ++ "}}}"

private def targetEntry (ports : Ports) (lookup : Option Lookup.Spec) (client : Entry ⊕ Pipeline) (owner : Option (Owner.Format × Owner.Origin))
    (opt : Wasm.Command.Options)
    (caps : Option Store.Spending) (input : Option ByteArray) (extra : List Proposal) :
    Except String Wasm.Command.Result := do
  if opt.fromHeader || opt.search.receiptBytes.isSome then
    throw "--from-header and --receipt-bytes require a closed pool"
  let e := host ports lookup client
  authorize caps e.calls
  let ns := (opt.invocation.map (·.lengths)).getD []
  let values := opt.invocation.bind (·.words)
  let format := (opt.invocation.map (·.format)).getD .text
  if format != .text && e.usesWords && values.isNone then
    let flag := if format == .table then "--quote-table" else "--quote-json"
    throw s!"{flag} requires --words when an argument bounds scratch"
  let quote ← opt.invocation.mapM fun r => quoteAt e r.lengths values
  if let some (.extend,origin) := owner then
    if let some ws := values then
      let atLength := match origin with
        | .fresh => 3
        | .resume _ => 4
      let some n := ws[atLength]? | throw "--words requires the destination length"
      if n.toNat > e.limit then
        throw s!"--words destination length {n.toNat} exceeds --upto limit {e.limit}"
      if let .resume bound := origin then
        let some spare := ws[5]? | throw "--words requires spare after the destination length"
        if spare.toNat > bound then
          throw s!"--words destination spare {spare.toNat} exceeds --resume limit {bound}"
  let resume ← match owner with
    | some (_, .resume bound) => do
      if let some ws := values then
        let some spare := ws[3]? | throw "--words requires spare after fuel,space,depth"
        if spare.toNat > bound then
          throw s!"--words spare {spare.toNat} exceeds --resume limit {bound}"
      pure s!" spare<={bound}"
    | _ => pure ""
  let a ← select ports lookup client opt.search ns (opt.invocation.bind (·.ops)) input extra (values.getD [])
    opt.packing
  if format != .text then
    let base := quoteJson e client a ns values owner
    if format == .json then return ⟨base,a.bytes⟩
    let [n] := ns | throw "--quote-table requires a single reader length"
    let prices := table e a n (values.getD [])
    let rows := String.intercalate "," (prices.map Price.row).toList
    let out := "{\"schema\":\"lorenz.table.v1\",\"base\":" ++ base ++
      ",\"imageOps\":" ++ toString a.bill.ops ++ ",\"rows\":[" ++ rows ++ "]}"
    return ⟨out,a.bytes⟩
  let detail := match quote with
    | none => ""
    | some text => s!"\nrequest {text} guest_ops<={a.opsAt ns}"
  let names := ports.names ++ (lookup.map (·.name)).toList
  return ⟨s!"certified {summary ports lookup client}{resume}\n{a.bill.describe} input_offset=0 " ++
    s!"scratch_offset={a.scratch}{a.layoutDetail} import=lorenz.{String.intercalate ",lorenz." names}{detail}",a.bytes⟩

def target (root : Modules.Project) (opt : Wasm.Command.Options)
    (caps : Option Store.Spending) (input : Option ByteArray) (extra : List Proposal) :
    Except String Wasm.Command.Result := do
  let app ← Lookup.parse root
  targetEntry app.ports app.lookup app.priced none opt caps input extra

/-- The certified entry itself decides whether staging can be elided. -/
def owner {p limit origin} (a : Owner.Artifact p limit origin) (opt : Wasm.Command.Options)
    (caps : Option Store.Spending) (input : Option ByteArray) (extra : List Proposal) :
    Except String Wasm.Command.Result :=
  targetEntry {} none (.inl a.entry) (some (a.format,origin)) opt caps input extra

end Lorenz.Plugin.Command
