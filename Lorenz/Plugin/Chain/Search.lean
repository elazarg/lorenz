import Lorenz.Plugin.Chain.Certificate
import Lorenz.Plugin.Chain.Emit
import Lorenz.Plugin.Search

/-!
# Select two compatible stage implementations under a common budget

Lower each stage once per implementation. Compare the complete wrapper
for every pairing, since the best stage in isolation need not give the
best combined module or fit the request at the given input lengths.
-/
namespace Lorenz.Plugin.Chain

structure Artifact (c : Chain) where
  bytes : ByteArray
  checked : Certificate c bytes

def Artifact.bill {c} (a : Artifact c) := a.checked.bill
def Artifact.opsAt {c} (a : Artifact c) (ns : List Nat) := (a.checked.boundAt ns).ops

structure Selection (c : Chain) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    extends Artifact c where
  within : toArtifact.bill.Fits (req.limit toArtifact.bill)
  request : toArtifact.opsAt ns ≤ ops.getD (toArtifact.opsAt ns)

private def plans (c : Chain) (baseline : Bool) : List (Except String (Prepared c)) :=
  let first := (Plugin.implementations baseline c.first.provider.body).map (· c.first)
  let last := (Plugin.implementations baseline c.last.provider.body).map (· c.last)
  first.flatMap fun p => last.map fun q => do prepare (← p) (← q)

/-- Try the reference pair first. Preserve its diagnostic if no combination
matches every instruction, including the call sites in the wrapper. -/
def validate (c : Chain) (bytes : ByteArray) : Except String (Certificate c bytes) := do
  let mut failure := none
  for plan in plans c false do
    match plan.bind (certify · bytes) with
    | .ok checked => return checked
    | .error msg => if failure.isNone then failure := some msg
  throw (failure.getD "no plugin chain implementation")

private def generate {c : Chain} (p : Prepared c) : Except String (Artifact c) := do
  let bytes := emit p.image
  return ⟨bytes,← certify p bytes⟩

def select (c : Chain) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) :
    Except String (Selection c req ns ops) := do
  let ⟨a,h,r⟩ ← Search.choose (Artifact.bill (c := c)) Artifact.opsAt
    (fun bytes => return ⟨bytes,← validate c bytes⟩)
    (fun baseline => (plans c baseline).map (·.bind generate))
    req ns ops input extra
  return ⟨a,h,r⟩

end Lorenz.Plugin.Chain
