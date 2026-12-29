import Lorenz.Interval

/-!
# Symbolic facts from an exact partition

Independent intervals lose the relation between two variable parts.
Remember a difference only when both the original total and the
withdrawal have exact names. Recombination checks the returned amount
against the debit, never just the identity of an owner.
-/
namespace Lorenz.Static.Transfer
open Fact
variable {root : Tree} {m w : Mark} {n k : Nat} {t : Term}

/-- A constant debit already has a precise interval translation. -/
def remainder (m w : Mark) : Mark :=
  match exactAmount m, exactAmount w with
  | some base, some (.ref p a b) => .difference base (.ref p a b)
  | _, _ => subtract m w

theorem remainder_ok (h : Holds root m (.atom n)) (hw : Holds root w (.atom k)) (ok : k ≤ n) :
    Holds root (remainder m w) (.atom (n - k)) := by
  unfold remainder
  split
  · rename_i _ _ _ _ base debit
    rw [Holds, exactAmount_ok h base, exactAmount_ok hw debit, Nat.sub_add_cancel ok]
  · exact subtract_ok h hw

/-- On refusal the entire original balance survives, and a known upper
bound for the request also bounds the balance strictly. -/
def refused (m w : Mark) : Mark :=
  match ceiling w with
  | some hi => atMost m (hi-1)
  | none => m

theorem refused_ok (h : Holds root m (.atom n)) (hw : Holds root w (.atom k)) (lt : ¬ k ≤ n) :
    Holds root (refused m w) (.atom n) := by
  unfold refused
  split
  · rename_i _ yes
    have := ceiling_ok hw yes
    exact atMost_ok h (by omega)
  · exact h

private def restore (m w : Mark) : Option Term :=
  match m with
  | .difference base debit => if exactAmount w = some debit then some base else none
  | _ => none

private theorem restore_ok (h : Holds root m (.atom n)) (hw : Holds root w (.atom k))
    (eq : restore m w = some t) : t.eval root = n + k := by
  cases m <;> simp only [restore] at eq <;> try contradiction
  split at eq
  · rename_i same
    cases eq
    rw [← exactAmount_ok hw same]
    exact Eq.symm h
  · contradiction

def recombine (m w : Mark) : Mark :=
  match restore m w, restore w m with
  | some t, _ | _, some t => .known t
  | none, none => add m w

theorem recombine_ok (h : Holds root m (.atom n)) (hw : Holds root w (.atom k)) :
    Holds root (recombine m w) (.atom (n + k)) := by
  unfold recombine
  split
  · exact known_ok (restore_ok h hw (by assumption))
  · rw [Nat.add_comm]
    exact known_ok (restore_ok hw h (by assumption))
  · exact add_ok h hw

end Lorenz.Static.Transfer
