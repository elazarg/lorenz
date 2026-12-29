import Proofs.Search

/-! Examples of the checked search library laws. -/
namespace Lorenz.Library.Search
open Scalar

private def sample : List Word := [0,2,2,4294967295]
private theorem sorted : Sorted sample := by unfold Sorted sample; decide +kernel
private theorem fits : sample.length < 2^32 := by decide +kernel

example (key : Word) : api.bisectRight.run [] [] [key] = ([],0) := by
  rw [bisect_right ((show Sorted [] from .nil).upper key)]
  rfl

example : api.bisectLeft.run sample [] [2] = (sample,1) := by
  rw [bisect_left (sorted.lower 2)]
  rfl

example : api.bisectRight.run sample [] [2] = (sample,3) := by
  rw [bisect_right (sorted.upper 2)]
  rfl

example : api.bisectRight.run sample [] [4294967295] = (sample,4) := by
  rw [bisect_right (sorted.upper 4294967295)]
  rfl

example : (api.closedIntervalCount.run sample [] [2,4294967295]).2.toNat = 3 := by
  rw [(closed_interval_count fits (sorted.lower 2) (sorted.upper 4294967295)).2]
  rfl

example : (api.closedIntervalCount.run sample [] [2,0]).2.toNat = 0 := by
  rw [(closed_interval_count fits (sorted.lower 2) (sorted.upper 0)).2]
  rfl

example : api.containsKey.run sample [] [1] = (sample,0) := by
  rw [contains_key fits (sorted.lower 1) (sorted.upper 1)]
  rfl

example : api.hasExactly.run sample [] [2,2] = (sample,1) := by
  rw [has_exactly fits (sorted.lower 2) (sorted.upper 2) 2]
  rfl

-- Admission supplies the length premise at a real search call.
private def lookup (f : Loan.Func) := Named.loan f [] "a" [] (.cons (.lit 2) .nil)

private def pool : Static.Block Static.unitSize Static.unitSize :=
  .seq (.prim .newBuffer) (.seq (.prim (.push 2)) (.seq .unit
    (.seq (lookup api.containsKey)
      (.seq (Named.eraseWord (.pair .buffer .unit)) (.seq .ununit (.prim .publish))))))

private theorem paid :
    pool.code.admit Store.sem () ⟨128,2,1⟩ = some (pool.code.run Store.sem () 2) :=
  pool.check_sound _ (by decide +kernel)

private theorem lookup_result (f : Loan.Func) :
    ((lookup f).code.run Store.sem (Buffer.ofList [2], ()) 0).1 =
      let r := Named.editBuffer f (Buffer.ofList [2]) [] [2]
      (r.1, r.2, ()) := rfl

example : ((lookup api.containsKey).code.run Store.sem (Buffer.ofList [2], ()) 0).1 =
    ((1 : Word), Buffer.ofList [2], ()) := by
  have seen : Buffer.ofList [2] ∈ Store.editBuffers pool.code () 2 := List.mem_cons_self
  rw [lookup_result, contains_in_pool (p := pool) paid (by decide) seen (by unfold Sorted; decide) 2]
  rfl

-- An unpaid reference path may still contain the same array.
example : Buffer.ofList [2] ∈ Store.editBuffers pool.code () 0 ∧
    pool.code.admit Store.sem () ⟨128,0,1⟩ = none := ⟨List.mem_cons_self, rfl⟩

-- The observer visits only the active arm, without the framed sibling.
private def visits : Prog Store.Op (Sum Buffer Buffer × Buffer) (Sum Buffer Buffer × Buffer) :=
  let read := Named.pureEdit (a := .buffer) (b := .buffer) id (fun _ => rfl)
  .loop 2 (.call (.first (.branch (.seq read.code .inl) .inr)))

example (b other : Buffer) (s : Nat) :
    Store.editBuffers visits (.inl b, other) s = [b,b] ∧
    Store.editBuffers visits (.inr b, other) s = [] := ⟨rfl,rfl⟩

-- Repeated readers use one entry context, even with no free cells.
open Named in
example (f : Loan.Func) (r : Reader [("a", .buffer)])
    (b : Buffer) (small : b.cells ≤ 2^32) :
    ∀ ys ∈ b.data :: inputs [r,r] (b,()), ys.length < 2^32 := by
  let p := loan f [] "a" [r,r] .nil
  have seen : Store.editInputs p.code (b,()) 0 ⊆ Store.editInputs p.code (b,()) 0 :=
    fun _ mem => mem
  exact p.shape.loan_lengths (a := (b,())) (Nat.le_refl _) small seen

-- A sealed sum exposes only the chosen arm, including a pending buffer.
example (b : Buffer) (p : Pending) :
    (Static.Kind.pair .buffer (.sealed "tag" (.sum .unit .pending))).buffers
      (b, .inr p) = [b,p.buf] := rfl

-- The left predicate is a true prefix despite the local inversions.
example : api.bisectLeft.run [2,1,4,3] [] [3] = ([2,1,4,3],2) := by
  have h : LowerCut [2,1,4,3] 3 2 := by
    refine ⟨by decide, ?_⟩
    intro i hi
    change i < 4 at hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> decide +revert
  rw [bisect_left h]
  rfl

-- A sorted array can contain the key while both cut positions saturate.
-- Work symbolically to avoid allocating four billion words.
example (n : Nat) (long : 2^32 - 1 ≤ n) :
    let xs := List.replicate n (0 : Word) ++ [1]
    (1 : Word) ∈ xs ∧ (api.containsKey.run xs [] [1]).2 = 0 := by
  let xs := List.replicate n (0 : Word) ++ [1]
  have ordered : Sorted xs := by
    simp [Sorted, xs, List.pairwise_append, List.pairwise_replicate, List.mem_replicate]
  have left : lowerRank xs 1 = n := by
    simp [lowerRank, xs, List.countP_append, List.countP_replicate]
  have right : upperRank xs 1 = n + 1 := by
    simp [upperRank, xs, List.countP_append, List.countP_replicate]
  have same : position (lowerRank xs 1) = position (upperRank xs 1) := by
    rw [left, right, position, position, Nat.min_eq_right long, Nat.min_eq_right (by omega)]
  refine ⟨by simp, ?_⟩
  rw [contains_cut (ordered.lower 1) (ordered.upper 1), ite_eq_left same]

end Lorenz.Library.Search

def main : IO Unit := IO.println "Search laws checked on endpoints, duplicates, reversed intervals and an admitted pool."
