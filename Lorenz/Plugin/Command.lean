import Lorenz.Plugin.Source
import Lorenz.Plugin.Emit
import Lorenz.Plugin.MemoryMeter
import Lorenz.Wasm.Command

/-! Frontend for source execution, compilation and independent binary replay. -/
namespace Lorenz.Plugin.Command
open Wasm

private def authorize (caps : Option Store.Spending) (grant : Nat) : Except String Unit := do
  let some limits := caps | return
  let allowed := (limits.lookup "Calls").getD 0
  unless grant ≤ allowed do throw s!"Calls needs {grant}, --allow supplies {allowed}"

private def summary (e : Entry) :=
  s!"plugin {e.provider.name} input<={e.limit} words={e.provider.params.length} " ++
    s!"steps<={e.work} cells<={e.room} frames<=1 Calls<=1"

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

private def simulate (e : Entry) (trace : Bool) (xs : List Word) (q : Request) :
    Except String String := do
  let b := allowance q.steps q.cells q.frames
  let first := report (e.run xs q.words b q.calls.toNat (fun _ => !q.refuse)) q.calls
  unless trace do return first
  let u := e.usage xs q.words b q.calls.toNat
  let p := (← prepare e).plan
  return details first u (p.tally xs q.words q.steps q.cells q.frames q.calls)

/-- On denial there is no input to stage, even if the file exceeds
the guest's memory. The trace still includes the failed gate. -/
private def denied (e : Entry) (trace : Bool) (n : Nat) (q : Request) : Except String String := do
  let first := report ⟨0,none⟩ q.calls
  unless trace do return first
  let p := (← prepare e).plan
  let env := Scalar.values ([BitVec.ofNat 32 n,q.steps,q.cells,q.frames,q.calls] ++ q.words)
  let (some false,m) := Memory.gateMeter p env | throw "source and guest admission gates disagree"
  return details first .zero m

def file (e : Entry) (trace : Bool) (path : System.FilePath) (args : List String)
    (caps : Option Store.Spending) : IO (Except String String) := do
  match request e args caps with
  | .error err => return .error err
  | .ok q =>
    try
      let stat ← path.metadata
      if stat.type != .file then return .error "expected a regular plugin input file"
      let n := stat.byteSize.toNat
      if n ≥ 2^32 then return .error "plugin input length must fit in 32 bits"
      unless e.admitted n (allowance q.steps q.cells q.frames) do
        return denied e trace n q
      let data ← IO.FS.withFile path .read fun h => h.read (n+1).toUSize
      if data.size != n then return .error "plugin input length changed or read was incomplete"
      let xs := data.data.toList.map fun x => BitVec.ofNat 32 x.toNat
      return simulate e trace xs q
    catch _ => return .error s!"cannot read plugin input '{path}'"

def source (root : Modules.Project) (mode : String) (args : List String)
    (caps : Option Store.Spending) : Except String String := do
  let e ← parse root
  if mode == "run" || mode == "trace" then
    let csv :: rest := args | throw "expected INPUT_CSV or --bytes FILE"
    return ← simulate e (mode == "trace") (← CLI.parseArray csv).data (← request e rest caps)
  authorize caps 1
  if mode == "price" then
    let [raw] := args | throw "expected price FILE N"
    let n ← CLI.natural "input length" raw
    unless n ≤ e.limit do throw s!"length exceeds plugin limit {e.limit}"
    let b := e.quote n
    return s!"plugin {e.provider.name} n={n} steps<={b.steps} cells<={b.cells} frames<=1 Calls<=1"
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
  let c ← prepare e
  let mut best := input.getD (Emit.module c.plan)
  for candidate in extra do
    let _ ← (certify c candidate.bytes).mapError (fun msg => s!"{candidate.label} rejected: {msg}")
    if candidate.bytes.size < best.size then best := candidate.bytes
  let a ← certify c best
  let cap := opt.search.limit a.bill
  unless a.bill.Fits cap do
    throw s!"plugin exceeds target limits {cap.describe}\nrequires {a.bill.describe}"
  return ⟨s!"certified {summary e}\n{a.bill.describe} input_offset=0 " ++
    s!"scratch_offset={4 * c.plan.limit} import=lorenz.publish",best⟩

end Lorenz.Plugin.Command
