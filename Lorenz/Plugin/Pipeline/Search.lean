import Lorenz.Plugin.Pipeline.Certificate
import Lorenz.Plugin.Pipeline.Emit
import Lorenz.Plugin.Search
import Lorenz.Plugin.Pipeline.Choices

/-!
# Select a checked sequence under a common budget

Generation and replay consider the same bounded collection of
implementations. Compare complete modules at the requested lengths.
-/
namespace Lorenz.Plugin.Pipeline

structure Artifact (c : Pipeline) where
  bytes : ByteArray
  checked : Certificate c bytes

def Artifact.bill {c} (a : Artifact c) := a.checked.bill
def Artifact.opsAt {c} (a : Artifact c) (ns : List Nat) (priced : List Wasm.Word) :=
  (a.checked.boundAt ns priced).ops

structure Selection (c : Pipeline) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (priced : List Wasm.Word) extends Artifact c where
  within : toArtifact.bill.Fits (req.limit toArtifact.bill)
  request : toArtifact.opsAt ns priced ≤ ops.getD (toArtifact.opsAt ns priced)

private def queries : Pipeline → Bool
  | .last e => hasQuery e.provider.body
  | .more e t => hasQuery e.provider.body || queries t

private def plans (c : Pipeline) (baseline : Bool) (replay : Bool := false) : List (List (Except String (Prepared c))) :=
  -- Keep reference and older optimized bytes replayable without
  -- increasing the product of choices explored during compilation.
  let past := if replay && queries c then choices c baseline false else []
  let helpers := choices c baseline ++ past
  let rates := schedules c baseline
  -- Files from the first shared compiler computed every price up front.
  let legacy := if replay then (rates.filter (·.share)).map ({· with delay := false}) else []
  (rates ++ legacy).map fun pr => helpers.map (·.bind (prepareWith pr))

/-- Keep one diagnosis per gate layout. A mismatch in the number of
locals on one layout must not obscure a bad instruction on the other. -/
def validate (c : Pipeline) (bytes : ByteArray) : Except String (Certificate c bytes) := do
  let mut failures := []
  for group in plans c false true do
    let mut failure := none
    for plan in group do
      match plan.bind (certify · bytes) with
      | .ok checked => return checked
      | .error msg => if failure.isNone then failure := some msg
    if let some msg := failure then failures := msg :: failures
  if failures.isEmpty then throw "no plugin pipeline implementation"
  throw (String.intercalate "\n" failures.reverse.eraseDups)

private def generate {c : Pipeline} (p : Prepared c) : Except String (Artifact c) := do
  let bytes := emit p.image
  return ⟨bytes,← certify p bytes⟩

def select (c : Pipeline) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) (priced : List Wasm.Word := []) :
    Except String (Selection c req ns ops priced) := do
  let ⟨a,h,r⟩ ← Search.choose (Artifact.bill (c := c)) (fun a ns => a.opsAt ns priced)
    (fun bytes => return ⟨bytes,← validate c bytes⟩)
    (fun baseline => (plans c baseline).flatten.map (·.bind generate))
    req ns ops input extra
  return ⟨a,h,r⟩

end Lorenz.Plugin.Pipeline
