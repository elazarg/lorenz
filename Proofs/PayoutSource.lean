import Lorenz.Proof.Block
import Lorenz.Stream.Until

/-!
# Checking the payout source and selecting its scans

The kernel checks both parses against explicit blocks. The equations
`policies` and `batches` require exactly one matching loop per provider,
so no default block can stand in for a missing scan.
-/
namespace Lorenz.Library.Payout
open Named Lorenz.Stream Scalar

def source := include_str "../examples/plugins/summarize.lorlib"
def onceSource := include_str "../examples/plugins/summarize-once.lorlib"

def parsed (src : String) := do
  let f ← embeddedStream src "payout"
  guard (f.readers == ["batch","policy"] && f.params == ["control"] && f.returnsWord)
  return f.body

def original := kernel_block ((parsed source).getD .skip)
def once := kernel_block ((parsed onceSource).getD .skip)

theorem original_ok : parsed source = some original := by kernel_rfl
theorem once_ok : parsed onceSource = some once := by kernel_rfl

/-- Every foreach over a particular input and binder, including nested scans. -/
def bodies (i : Nat) (key : String) : Block → List Block
  | .skip | .step _ | .call _ => []
  | .seq a b | .branch _ a b => bodies i key a ++ bodies i key b
  | .scan (.each j x) b =>
    if j = i ∧ key = x then b :: bodies i key b else bodies i key b
  | .scan _ b => bodies i key b

def visits (reader : Nat) (src : String) := (parsed src).map (bodies reader "y")

def visit (fast : Bool) := if fast then
  kernel_block ((bodies 1 "y" once).headD .skip)
  else kernel_block ((bodies 1 "y" original).headD .skip)

def batchVisit (fast : Bool) := if fast then
  kernel_block ((bodies 0 "y" once).headD .skip)
  else kernel_block ((bodies 0 "y" original).headD .skip)

theorem policies (fast : Bool) : visits 1 (if fast then onceSource else source) =
    some [visit fast] := by
  cases fast
  · rw [visits, ite_eq_right (by decide), original_ok]; rfl
  · rw [visits, ite_eq_left rfl, once_ok]; rfl

theorem batches (fast : Bool) : visits 0 (if fast then onceSource else source) =
    some [batchVisit fast] := by
  cases fast
  · rw [visits, ite_eq_right (by decide), original_ok]; rfl
  · rw [visits, ite_eq_left rfl, once_ok]; rfl

end Lorenz.Library.Payout
