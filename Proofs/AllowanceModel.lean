import Proofs.PayoutBatch

/-! A successful batch yields one triple per payee. The last word of
each triple is reserved for the allowance lookup. -/
namespace Lorenz.Library.Allowance
open Scalar Payout.Batch

def groupFrom (batch : List Word) : Word → Word → List Word → Option (List Word)
  | _, left, [] => if left = 0 then some [] else none
  | _, _, [_] => none
  | pos, left, key :: x :: xs =>
    let own := firstAt key pos 0 batch
    let total := amount key batch
    if x ≠ 0 ∧ x ≤ left then
      (groupFrom batch (pos + 1 + 1) (left - x) xs).map fun rest =>
        if own then key :: total :: 0 :: rest else rest
    else none

def group (batch : List Word) (control : Word) : Option (List Word) :=
  groupFrom batch 0 control batch

end Lorenz.Library.Allowance
