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

structure Artifact (c : Pipeline) (ports : Ports := {}) (lookup : Option Lookup.Spec := none) where
  bytes : ByteArray
  checked : Certificate c bytes ports lookup

def Artifact.bill {c ports lookup} (a : Artifact c ports lookup) := a.checked.bill
def Artifact.opsAt {c ports lookup} (a : Artifact c ports lookup) (ns : List Nat) (priced : List Wasm.Word) :=
  let edge := lookup.map (·.forRequest c ns priced)
  (charge ports edge (a.checked.boundAt ns priced)).ops

structure Selection (c : Pipeline) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (priced : List Wasm.Word) (ports : Ports := {}) (lookup : Option Lookup.Spec := none)
    extends Artifact c ports lookup where
  within : toArtifact.bill.Fits (req.limit toArtifact.bill)
  request : toArtifact.opsAt ns priced ≤ ops.getD (toArtifact.opsAt ns priced)

private def anyBody (test : Stream.Block → Bool) : Pipeline → Bool
  | .last e => test e.provider.body
  | .more e t => test e.provider.body || anyBody test t

private def plans (c : Pipeline) (baseline : Bool) (replay : Bool := false) : List (List (Except String (Prepared c))) :=
  -- Keep reference and older optimized bytes replayable without
  -- increasing the product of choices explored during compilation.
  -- Rebuild the old menus before sampling. Their original ordering,
  -- bytes and operation prices can affect which schedules survived.
  let stores := if replay && anyBody hasUpdate c then choices c baseline (elide := false) else []
  let past := if replay && anyBody hasQuery c then choices c baseline false false else []
  let helpers := choices c baseline ++ stores ++ past
  let rates := schedules c baseline
  -- Files from the first shared compiler computed every price up front.
  let legacy := if replay then (rates.filter (·.share)).map ({· with delay := false}) else []
  (rates ++ legacy).map fun pr => helpers.map (·.bind (prepareWith pr))

/-- Keep one diagnosis per gate layout. A mismatch in the number of
locals on one layout must not obscure a bad instruction on the other. -/
def validatePorts (ports : Ports) (c : Pipeline) (bytes : ByteArray)
    (lookup : Option Lookup.Spec := none) : Except String (Certificate c bytes ports lookup) := do
  let mut failures := []
  -- Always include the compiler's reference schedule. Specialized row
  -- cursors can differ even when no helper runs a source-level query.
  for group in plans c false true ++ plans c true do
    let mut failure := none
    for plan in group do
      match plan.bind (certifyPorts ports · bytes lookup) with
      | .ok checked => return checked
      | .error msg => if failure.isNone then failure := some msg
    if let some msg := failure then failures := msg :: failures
  if failures.isEmpty then throw "no plugin pipeline implementation"
  throw (String.intercalate "\n" failures.reverse.eraseDups)

def validate (c : Pipeline) (bytes : ByteArray) : Except String (Certificate c bytes) :=
  validatePorts {} c bytes

private def generate {c : Pipeline} (ports : Ports) (lookup : Option Lookup.Spec) (p : Prepared c) :
    Except String (Artifact c ports lookup) := do
  let bytes := match lookup with
    | some s => emitLookup ports s p.image
    | none => emitPorts ports p.image
  return ⟨bytes,← certifyPorts ports p bytes lookup⟩

def selectPorts (ports : Ports) (c : Pipeline) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) (priced : List Wasm.Word := [])
    (lookup : Option Lookup.Spec := none) : Except String (Selection c req ns ops priced ports lookup) := do
  let ⟨a,h,r⟩ ← Search.choose (Artifact.bill (c := c) (ports := ports) (lookup := lookup)) (fun a ns => a.opsAt ns priced)
    (fun bytes => return ⟨bytes,← validatePorts ports c bytes lookup⟩)
    (fun baseline => (plans c baseline).flatten.map (·.bind (generate ports lookup)))
    req ns ops input extra
  return ⟨a,h,r⟩

def select (c : Pipeline) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) (priced : List Wasm.Word := []) :
    Except String (Selection c req ns ops priced) :=
  selectPorts {} c req ns ops input extra priced

end Lorenz.Plugin.Pipeline
