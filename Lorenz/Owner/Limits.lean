import Lorenz.Owner.Plan
import Lorenz.Owner.Script
import Lorenz.ScalarSize

/-!
# Bound compiler work before expansion

Source blocks can share callees. A sequence can also run its second
operation on many symbolic paths. Charge each visit by the number of
incoming alternatives. A separate walk counts scalar expressions
before any sharing pass or backend traversal of the generated script.
-/
namespace Lorenz.Owner
open Scalar

private def expansion (p : Plan) (width : Nat) : Check Nat := do
  let left ← get
  if width > left then failure
  set (left - width)
  match p with
  | .seq a b => expansion b (← expansion a width)
  | .first a | .call a => expansion a width
  | .branch a b => return max (← expansion a width) (← expansion b width)
  | .guard | .push => return 2 * width
  | .reserve _ | .stream .. => return 3 * width
  | .request _ => return 4 * width
  | _ => return width

private def count (p : Script) : Check Unit := do
  visit
  match p with
  | .bind _ e q => e.visitTree; count q
  | .branch e y n => e.visitTree; count y; count n
  | .reply head runs =>
    head.forM Expr.visitTree
    for (n,x) in runs do
      n.visitTree
      x.visitTree
  | .deny => pure ()

def Plan.fits (p : Plan) := ((expansion p 1).run 32768).isSome

def Script.fits (p : Script) := ((count p).run 32768).isSome

end Lorenz.Owner
