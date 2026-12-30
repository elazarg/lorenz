import Proofs.PayoutBatch

/-! An executable payout on pairs of i32 words. A failed provider publishes nothing. -/
namespace Lorenz.Library.Payout
open Scalar Batch

/-- Process a suffix of the batch. Position counts words, starting at zero.
The original checks the cap on every occurrence. The optimized provider
checks it only on the first, when both providers emit the aggregate. -/
def payoutFrom (fast : Bool) (batch policy : List Word) :
    Word → Word → List Word → Option (List Word)
  | _, left, [] => if left = 0 then some [] else none
  | _, _, [_] => none
  | pos, left, key :: x :: xs =>
    let own := firstAt key pos 0 batch
    let total := amount key batch
    let cap := (firstCap key policy).getD 0
    if (x ≠ 0 ∧ x ≤ left) ∧ ((fast = false ∨ own = true) → cap ≠ 0 ∧ total ≤ cap) then
      (payoutFrom fast batch policy (pos + 1 + 1) (left - x) xs).map fun rest =>
        if own then key :: total :: rest else rest
    else none

def payout (fast : Bool) (batch policy : List Word) (control : Word) : Option (List Word) :=
  if policy.length % 2 = 0 then payoutFrom fast batch policy 0 control batch else none

end Lorenz.Library.Payout
