import Lorenz.Plugin.Source
import Lorenz.Plugin.Search
import Lorenz.Plugin.GateMeter
import Lorenz.Wasm.Command

/-! Frontend for source execution, compilation and independent binary replay. -/
namespace Lorenz.Plugin.Command
open Wasm

private def authorize (caps : Option Store.Spending) (grant : Nat) : Except String Unit := do
  let some limits := caps | return
  let allowed := (limits.lookup "Calls").getD 0
  unless grant ≤ allowed do throw s!"Calls needs {grant}, --allow supplies {allowed}"

private def summary (e : Entry) :=
  let k := e.provider.readers.length
  let inputs := if k == 1 then "" else s!"readers={k} "
  let work := if e.provider.stepRates.isSome then s!"{e.provider.formula} + 4" else toString e.work
  let room := if k == 1 && e.provider.widthRates.isNone then toString e.room
    else s!"sum(lengths) + ({e.provider.widthFormula})"
  let key := if k == 1 || (e.provider.stepRates.isSome && e.provider.widthRates.isSome)
    then "" else " n=max(lengths)"
  let labels := if e.provider.stepRates.isSome || e.provider.widthRates.isSome then
    s!" lengths=({String.intercalate "," e.provider.readers})" else ""
  s!"plugin {e.provider.name} {inputs}input<={e.limit} words={e.provider.params.length} " ++
    s!"steps<={work} cells<={room} frames<=1 Calls<=1{key}{labels}"

private def status : Nat → String
  | 0 => "denied"
  | 1 => "invalid"
  | 2 => "exhausted"
  | 3 => "refused"
  | _ => "accepted"

private structure Request where
  steps : Word
  cells : Word
  frames : Word
  calls : Word
  words : List Word
  refuse : Bool

private def request (e : Entry) (args : List String) (caps : Option Store.Spending) :
    Except String Request := do
  let work :: space :: depth :: grant :: rest := args
    | throw "expected STEPS CELLS FRAMES CALLS [WORD ...] [--refuse] after plugin input"
  let steps ← CLI.parseWord work
  let cells ← CLI.parseWord space
  let frames ← CLI.parseWord depth
  let calls ← CLI.parseWord grant
  authorize caps calls.toNat
  let refuse := rest.contains "--refuse"
  let words ← (rest.erase "--refuse").mapM CLI.parseWord
  unless words.length == e.provider.params.length do
    throw s!"expected {e.provider.params.length} word arguments"
  return ⟨steps,cells,frames,calls,words,refuse⟩

private def report (r : Outcome) (calls : Word) :=
  let payload := match r.sent with
    | none => "none"
    | some out => CLI.words (.ofList out)
  s!"{status r.status} status={r.status} sent={payload} " ++
    s!"spent={r.spent} remaining={r.remaining calls.toNat}"

private def details (first : String) (u : Usage) (m : Cost) :=
  let charge := s!"work={u.steps.peak} cells={u.cells.peak} frames={u.frames.peak}"
  s!"{first}\n{charge}\nops={m.ops} stack={m.stack} control={m.control}"

/-- Replay the specified bytes, or the same default build as `compile`. -/
private def tracePlan (e : Entry) (trace : Bool) (input : Option ByteArray) :
    Except String (Option Plan) := do
  unless trace do return none
  return some (← Plugin.select e {} [] none input []).checked.plan

private def simulate (e : Entry) (trace : Option Plan) (rs : Stream.Readers) (q : Request) :
    Except String String := do
  let b := allowance q.steps q.cells q.frames
  let first := report (e.run rs q.words b q.calls.toNat (fun _ => !q.refuse)) q.calls
  let some p := trace | return first
  let u := e.usage rs q.words b q.calls.toNat
  return details first u (p.tally rs q.words q.steps q.cells q.frames q.calls)

/-- On denial there is no input to stage, even if the file exceeds
the guest's memory. The trace still includes the failed gate. -/
private def denied (trace : Option Plan) (ns : List Nat) (q : Request) : Except String String := do
  let first := report ⟨0,none⟩ q.calls
  let some p := trace | return first
  let env := Scalar.values (arguments ns q.words q.steps q.cells q.frames q.calls)
  let (some false,m) := Memory.gateMeter p env | throw "source and guest admission gates disagree"
  return details first .zero m

/-- The ABI fixes the number and order of arrays. Require an explicit
marker for each additional one so lengths and grants cannot trade places. -/
private def inputs (e : Entry) (first flag : String) (options : List String)
    (caps : Option Store.Spending) : Except String (List String × Request) := do
  let mut raw := [first]
  let mut rest := options
  for _ in [1:e.provider.readers.length] do
    let marker :: value :: more := rest | throw s!"expected {flag} for each additional input"
    unless marker == flag do throw s!"expected {flag} for each additional input"
    raw := value :: raw
    rest := more
  if rest.contains "--reader" || rest.contains "--reader-bytes" then
    throw s!"expected {e.provider.readers.length} input arrays of the same format"
  return (raw.reverse, ← request e rest caps)

/-- Check all file sizes and the complete budget before reading the first
payload. A changed file size invalidates the admission decision. -/
private def files (e : Entry) (trace : Option Plan) (paths : List String) (q : Request) :
    IO (Except String String) := do
  let mut files := []
  for name in paths do
    let path := System.FilePath.mk name
    try
      let stat ← path.metadata
      if stat.type != .file then return .error "expected a regular plugin input file"
      let n := stat.byteSize.toNat
      if n ≥ 2^32 then return .error "plugin input length must fit in 32 bits"
      files := (path,n) :: files
    catch _ => return .error s!"cannot read plugin input '{path}'"
  files := files.reverse
  let ns := files.map Prod.snd
  unless e.admitted ns (allowance q.steps q.cells q.frames) do
    return denied trace ns q
  let mut rs := []
  for (path,n) in files do
    try
      let data ← IO.FS.withFile path .read fun h => h.read (n+1).toUSize
      if data.size != n then return .error "plugin input length changed or read was incomplete"
      rs := (data.data.toList.map fun x => BitVec.ofNat 32 x.toNat) :: rs
    catch _ => return .error s!"cannot read plugin input '{path}'"
  return simulate e trace rs.reverse q

def file (e : Entry) (trace : Bool) (first : System.FilePath) (args : List String)
    (caps : Option Store.Spending) (input : Option ByteArray := none) : IO (Except String String) :=
  match inputs e first.toString "--reader-bytes" args caps, tracePlan e trace input with
  | .error msg, _ | _, .error msg => pure (.error msg)
  | .ok (paths,q), .ok plan => files e plan paths q

private def quoteAt (e : Entry) (ns : List Nat) : Except String String := do
  unless ns.length == e.provider.readers.length do
    throw s!"expected {e.provider.readers.length} plugin input lengths"
  let n := span ns
  unless n ≤ e.limit do throw s!"length exceeds plugin limit {e.limit}"
  let b := e.quote ns
  let detail := if ns.length == 1 then "" else s!"lengths={ns} "
  return s!"{detail}n={n} steps<={b.steps} cells<={b.cells} frames<=1 Calls<=1"

def source (root : Modules.Project) (mode : String) (args : List String)
    (caps : Option Store.Spending) (input : Option ByteArray := none) : Except String String := do
  let e ← parse root
  if mode == "run" || mode == "trace" then
    let csv :: rest := args | throw "expected INPUT_CSV or --bytes FILE"
    let (raw,q) ← inputs e csv "--reader" rest caps
    let rs ← raw.mapM fun item => return (← CLI.parseArray item).data
    return ← simulate e (← tracePlan e (mode == "trace") input) rs q
  authorize caps 1
  if mode == "price" then
    let ns ← args.mapM (CLI.natural "input length")
    return s!"plugin {e.provider.name} {← quoteAt e ns}"
  unless args.isEmpty && (mode == "check" || mode == "portable" || mode == "interface") do
    throw "expected a plugin command"
  return summary e

def target (root : Modules.Project) (opt : Wasm.Command.Options)
    (caps : Option Store.Spending) (input : Option ByteArray) (extra : List Proposal) :
    Except String Wasm.Command.Result := do
  if opt.fromHeader || opt.search.receiptBytes.isSome then
    throw "--from-header and --receipt-bytes require a closed pool"
  authorize caps 1
  let e ← parse root
  let ns := (opt.invocation.map (·.lengths)).getD []
  let quote ← opt.invocation.mapM fun r => quoteAt e r.lengths
  let a ← Plugin.select e opt.search ns (opt.invocation.bind (·.ops)) input extra
  let detail := match quote with
    | none => ""
    | some text => s!"\nrequest {text} guest_ops<={a.opsAt ns}"
  return ⟨s!"certified {summary e}\n{a.bill.describe} input_offset=0 " ++
    s!"scratch_offset={4 * a.checked.plan.scratch} import=lorenz.publish{detail}",a.bytes⟩

end Lorenz.Plugin.Command
