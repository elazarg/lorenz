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

end Sink
end Lorenz.Stream
