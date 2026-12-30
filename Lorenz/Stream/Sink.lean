import Lorenz.ScalarExpr

/-!
# A bounded output with one checkpoint

The array follows delivery order. A nonzero word commits the current segment.
Zero discards it. Discarding can recover space for later writes.
It cannot erase the high-water mark or change the cost of an earlier step.
-/
namespace Lorenz.Stream
open Scalar

structure Sink where
  buffer : Array Word
  size : Nat
  mark : Nat
  high : Nat
  size_eq : buffer.size = size
  marked : mark ≤ size
  bounded : size ≤ high

namespace Sink

/-- Stack view for stream proofs. Reads and writes operate directly on the array. -/
def data (s : Sink) : List Word := s.buffer.toList.reverse

theorem length_eq (s : Sink) : s.data.length = s.size := by simp [data, s.size_eq]

def empty : Sink := ⟨#[], 0, 0, 0, rfl, Nat.le_refl _, Nat.le_refl _⟩

@[simp] theorem empty_data : empty.data = [] := rfl

def push (s : Sink) (v : Word) : Sink :=
  ⟨s.buffer.push v, s.size + 1, s.mark, max s.high (s.size + 1),
    by simp [s.size_eq], Nat.le.step s.marked, Nat.le_max_right ..⟩

@[simp] theorem push_data (s : Sink) (v : Word) :
    (s.push v).data = v :: s.data := by simp [data, push]

def finish (s : Sink) (keep : Word) : Sink :=
  if keep = 0 then
    ⟨s.buffer.shrink s.mark, s.mark, s.mark, s.high,
      by rw [Array.size_shrink, s.size_eq, Nat.min_eq_left s.marked],
      Nat.le_refl _, Nat.le_trans s.marked s.bounded⟩
  else
    ⟨s.buffer, s.size, s.size, s.high, s.size_eq, Nat.le_refl _, s.bounded⟩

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
  change ((s.push v).data.reverse.take s.mark) = _
  rw [push_data, List.reverse_cons, List.take_append_of_le_length bound]
  rfl

theorem finish_data (s : Sink) (keep : Word) :
    (s.finish keep).data.reverse = if keep = 0 then s.committed else s.data.reverse := by
  unfold finish
  split <;> simp only [data, committed, List.reverse_reverse, Array.toList_shrink]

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
  if s.mark ≤ i then s.buffer[i]? else none

theorem pending?_eq_none_iff (s : Sink) (i : Nat) :
    s.pending? i = none ↔ ¬ (s.mark ≤ i ∧ i < s.size) := by
  unfold pending?
  split <;> simp [s.size_eq] <;> omega

theorem pending?_eq_some_iff (s : Sink) (i : Nat) (x : Word) :
    s.pending? i = some x ↔ s.mark ≤ i ∧ i < s.size ∧ s.data.reverse[i]? = some x := by
  by_cases h : s.mark ≤ i ∧ i < s.size
  · simp [pending?, h.1, h.2, data]
  · simp [(pending?_eq_none_iff s i).mpr h, ← and_assoc, h]

/-- Replace a pending word at its delivery index. Misses leave the sink intact. -/
def put (s : Sink) (i : Nat) (v : Word) : Sink :=
  { s with
    buffer := if h : s.mark ≤ i ∧ i < s.size then
      s.buffer.set i v (by rw [s.size_eq]; exact h.2) else s.buffer
    size_eq := by split <;> simp [s.size_eq] }

theorem put_data (s : Sink) (i : Nat) (v : Word) (lo : s.mark ≤ i) (hi : i < s.size) :
    (s.put i v).data.reverse = s.data.reverse.set i v := by
  simp [put, lo, hi, data]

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
