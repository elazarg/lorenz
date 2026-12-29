import Lorenz.Plugin.Source
import Lorenz.Plugin.Emit
import Lorenz.Plugin.Certificate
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

private def simulate (e : Entry) (trace : Bool) (args : List String) (caps : Option Store.Spending) :
    Except String String := do
  let csv :: work :: space :: depth :: grant :: rest := args
    | throw "expected INPUT_CSV STEPS CELLS FRAMES CALLS [WORD ...] [--refuse]"
  let xs := (← CLI.parseArray csv).data
  let steps ← CLI.parseWord work
  let cells ← CLI.parseWord space
  let frames ← CLI.parseWord depth
  let calls ← CLI.parseWord grant
  authorize caps calls.toNat
  let refuse := rest.contains "--refuse"
  let words ← (rest.erase "--refuse").mapM CLI.parseWord
  unless words.length == e.provider.params.length do
    throw s!"expected {e.provider.params.length} word arguments"
  let b := allowance steps cells frames
  let r := e.run xs words b calls.toNat (fun _ => !refuse)
  let payload := match r.sent with
    | none => "none"
    | some out => CLI.words (.ofList out)
  let first := s!"{status r.status} status={r.status} sent={payload} " ++
    s!"spent={r.spent} remaining={r.remaining calls.toNat}"
  unless trace do return first
  let u := e.usage xs words b calls.toNat
  let charge := s!"work={u.steps.peak} cells={u.cells.peak} frames={u.frames.peak}"
  let p := (← prepare e).plan
  let m := p.tally xs words steps cells frames calls
  return s!"{first}\n{charge}\nops={m.ops} stack={m.stack} control={m.control}"

def source (root : Modules.Project) (mode : String) (args : List String)
    (caps : Option Store.Spending) : Except String String := do
  let e ← parse root
  if mode == "run" || mode == "trace" then return ← simulate e (mode == "trace") args caps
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
