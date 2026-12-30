import Lorenz.ScalarExpr

/-!
# A bounded output with one checkpoint

The stack is reversed. Finishing a segment commits it on a nonzero word
and discards it on zero. Discarding can recover space for later writes.
It cannot erase the high-water mark or change the cost of an earlier step.
-/
namespace Lorenz.Stream
open Scalar

structure Sink where
  data : List Word
  size : Nat
  mark : Nat
  high : Nat
  length_eq : data.length = size
  marked : mark ≤ size
  bounded : size ≤ high

namespace Sink

def empty : Sink := ⟨[], 0, 0, 0, rfl, Nat.le_refl _, Nat.le_refl _⟩

def push (s : Sink) (v : Word) : Sink :=
  ⟨v :: s.data, s.size + 1, s.mark, max s.high (s.size + 1),
    by simp [s.length_eq], Nat.le.step s.marked, Nat.le_max_right ..⟩

def finish (s : Sink) (keep : Word) : Sink :=
  if keep = 0 then
    ⟨s.data.drop (s.size - s.mark), s.mark, s.mark, s.high,
      by rw [List.length_drop, s.length_eq]; have := s.marked; omega,
      Nat.le_refl _, Nat.le_trans s.marked s.bounded⟩
  else
    ⟨s.data, s.size, s.size, s.high, s.length_eq, Nat.le_refl _, s.bounded⟩

@[simp] theorem finish_high (s : Sink) (keep : Word) :
    (s.finish keep).high = s.high := by unfold finish; split <;> rfl

@[simp] theorem finish_size (s : Sink) (keep : Word) :
    (s.finish keep).size = if keep = 0 then s.mark else s.size := by
  unfold finish; split <;> rfl

@[simp] theorem finish_mark (s : Sink) (keep : Word) :
    (s.finish keep).mark = (s.finish keep).size := by unfold finish; split <;> rfl

/-- The part a later discard cannot remove, in delivery order. -/
def committed (s : Sink) : List Word := s.data.reverse.take s.mark

@[simp] theorem push_committed (s : Sink) (v : Word) :
    (s.push v).committed = s.committed := by
  have bound : s.mark ≤ s.data.reverse.length := by
    rw [List.length_reverse, s.length_eq]; exact s.marked
  simp only [committed, push, List.reverse_cons, List.take_append_of_le_length bound]

theorem finish_data (s : Sink) (keep : Word) :
    (s.finish keep).data.reverse = if keep = 0 then s.committed else s.data.reverse := by
  unfold finish
  split
  · dsimp only
    rw [List.reverse_drop, s.length_eq, Nat.sub_sub_self s.marked]
    rfl
  · rfl

theorem finish_committed (s : Sink) (keep : Word) :
    (s.finish keep).committed = (s.finish keep).data.reverse := by
  unfold committed
  rw [finish_mark, ← (s.finish keep).length_eq, ← List.length_reverse (as := (s.finish keep).data)]
  exact List.take_length

theorem finish_prefix (s : Sink) (keep : Word) :
    (s.finish keep).data.reverse <+: s.data.reverse := by
  rw [finish_data]
  split
  · exact List.take_prefix ..
  · exact List.prefix_rfl

/-- Absolute output index in delivery order, restricted to the current segment. -/
def pending? (s : Sink) (i : Nat) : Option Word :=
  if s.mark ≤ i ∧ i < s.size then s.data[s.size - 1 - i]? else none

theorem pending?_eq_some_iff (s : Sink) (i : Nat) (x : Word) :
    s.pending? i = some x ↔ s.mark ≤ i ∧ i < s.size ∧ s.data.reverse[i]? = some x := by
  unfold pending?
  split
  · next h =>
    rw [List.getElem?_reverse (show i < s.data.length by rw [s.length_eq]; exact h.2), s.length_eq]
    simp [h.1, h.2]
  · next h => simp [← and_assoc, h]

theorem pending?_eq_none_iff (s : Sink) (i : Nat) :
    s.pending? i = none ↔ ¬ (s.mark ≤ i ∧ i < s.size) := by
  unfold pending?
  split
  · next h => simp [h, List.getElem?_eq_getElem (show s.size - 1 - i < s.data.length by
      rw [s.length_eq]; omega)]
  · simp_all

/-- Replace a pending word at its delivery index. Misses leave the sink intact. -/
def put (s : Sink) (i : Nat) (v : Word) : Sink :=
  { s with
    data := if s.mark ≤ i ∧ i < s.size then s.data.set (s.size - 1 - i) v else s.data
    length_eq := by split <;> simp [s.length_eq] }

theorem put_data (s : Sink) (i : Nat) (v : Word) (lo : s.mark ≤ i) (hi : i < s.size) :
    (s.put i v).data.reverse = s.data.reverse.set i v := by
  simp only [put, lo, hi, and_self, ↓reduceIte]
  apply List.ext_getElem
  · simp
  · intro j hj _
    simp only [List.length_reverse, List.length_set, s.length_eq] at hj
    simp only [List.getElem_reverse, List.getElem_set, List.length_set, s.length_eq]
    split <;> split <;> first | rfl | omega

@[simp] theorem put_size (s : Sink) (i : Nat) (v : Word) : (s.put i v).size = s.size := rfl
@[simp] theorem put_mark (s : Sink) (i : Nat) (v : Word) : (s.put i v).mark = s.mark := rfl
@[simp] theorem put_high (s : Sink) (i : Nat) (v : Word) : (s.put i v).high = s.high := rfl

theorem put_miss (s : Sink) (i : Nat) (v : Word) (h : ¬ (s.mark ≤ i ∧ i < s.size)) :
    s.put i v = s := by simp [put, h]

@[simp] theorem put_committed (s : Sink) (i : Nat) (v : Word) :
    (s.put i v).committed = s.committed := by
  by_cases h : s.mark ≤ i ∧ i < s.size
  · rw [committed, put_mark, put_data s i v h.1 h.2, List.take_set_of_le h.1]
    rfl
  · rw [put_miss s i v h]

end Sink
end Lorenz.Stream
