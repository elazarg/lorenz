import Proofs.PayoutModel

/-!
# Skipping repeat cap checks preserves the outcome

If an invalid cap were skipped on a successful run, some strictly
smaller unsigned offset would have to skip the same check. Descending
offsets are impossible, even if an input is long enough to wrap the
position counter.
-/
namespace Lorenz.Library.Payout
open Scalar Batch

def Covered (batch policy : List Word) (k : Word) : Prop :=
  let cap := (firstCap k policy).getD 0
  cap ≠ 0 ∧ amount k batch ≤ cap

private theorem earlier (batch policy : List Word) (k pos : Word)
    (bad : ¬Covered batch policy k) (i left : Word) (xs : List Word)
    (ok : payoutFrom true batch policy i left xs ≠ none)
    (before : firstAt k pos i xs = false) :
    ∃ p, p < pos ∧ firstAt k p 0 batch = false := by
  match xs with
  | [] => simp [firstAt] at before
  | [_] => simp [payoutFrom] at ok
  | key :: x :: tail =>
    rw [payoutFrom] at ok
    dsimp only at ok
    split at ok
    · rename_i checks
      by_cases hit : k = key ∧ i < pos
      · obtain ⟨rfl,lt⟩ := hit
        refine ⟨i,lt,?_⟩
        cases own : firstAt k i 0 batch
        · rfl
        · exact (bad (checks.2 (.inr own))).elim
      · have rest : firstAt k pos (i+1+1) tail = false := by
          simp [firstAt] at before
          by_cases eq : k = key
          · exact before (.inr (BitVec.not_lt.mp fun lt => hit ⟨eq,lt⟩))
          · exact before (.inl eq)
        exact earlier batch policy k pos bad (i+1+1) (left-x) tail
          (fun e => ok (by rw [e]; rfl)) rest
    · exact (ok rfl).elim

private theorem checked (batch policy : List Word) (control k : Word)
    (ok : payoutFrom true batch policy 0 control batch ≠ none)
    (bad : ¬Covered batch policy k) (pos : Word) : firstAt k pos 0 batch = true := by
  cases h : firstAt k pos 0 batch with
  | true => rfl
  | false =>
    obtain ⟨p,lt,fail⟩ := earlier batch policy k pos bad 0 control batch ok h
    rw [checked batch policy control k ok bad p] at fail
    contradiction
termination_by pos.toNat
decreasing_by exact lt

private theorem preserve (src dst : Bool) (batch policy : List Word)
    (safe : ∀ (k pos : Word), ((src = false ∨ firstAt k pos 0 batch = true) →
      Covered batch policy k) → (dst = false ∨ firstAt k pos 0 batch = true) →
      Covered batch policy k)
    (i left : Word) (xs : List Word) (ok : payoutFrom src batch policy i left xs ≠ none) :
    payoutFrom dst batch policy i left xs = payoutFrom src batch policy i left xs := by
  match xs with
  | [] | [_] => rfl
  | k :: x :: tail =>
    rw [payoutFrom] at ok
    dsimp only at ok
    split at ok
    · rename_i checks
      have rest := preserve src dst batch policy safe (i+1+1) (left-x) tail
        (fun e => ok (by rw [e]; rfl))
      rw [payoutFrom,payoutFrom]
      dsimp only
      rw [ite_eq_left ⟨checks.1,safe k i checks.2⟩, ite_eq_left checks,rest]
    · exact (ok rfl).elim

theorem payout_eq (batch policy : List Word) (control : Word) :
    payout true batch policy control = payout false batch policy control := by
  unfold payout
  split
  · by_cases ok : payoutFrom true batch policy 0 control batch = none
    · by_cases old : payoutFrom false batch policy 0 control batch = none
      · rw [ok,old]
      exact preserve false true batch policy (fun _ _ check _ => check (.inl rfl))
        0 control batch old
    · symm
      refine preserve true false batch policy ?_ 0 control batch ok
      intro k pos check _
      by_cases good : Covered batch policy k
      · exact good
      exact check (.inr (checked batch policy control k ok good pos))
  · rfl

end Lorenz.Library.Payout
