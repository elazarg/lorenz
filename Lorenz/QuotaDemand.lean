import Lorenz.Spending

/-!
# One demand algebra for both sides of a grant

A gate needs an amount before giving any of it back. The program and
its caller see different gates on the same trace. Project one resource
name at a time and use the same peak, net and replay operations as for
steps and storage. The aggregate replay does not choose a branch or
distinguish individual owners.
-/
namespace Lorenz.Store.Ledger

/-- A split and a merge move units between owners. The transferred
amount must be available, although the net cost is zero. A shortage
reports the original balance as the request less its shortfall. -/
def programGate : Movement → Nat × Nat
  | .grant n => (0,n)
  | .spend n | .settle n => (n,0)
  | .split n | .merge n => (n,n)
  | .short n gap => (n-gap,n-gap)

/-- The caller advances the whole grant and receives the unused part
at settlement. The application pays out of its own live balance. -/
def callerGate (m : Movement) : Nat × Nat := (grant m, returned m)

def gates (price : Movement → Nat × Nat) (tag : String) (log : List Event) : List (Nat × Nat) :=
  log.filterMap fun
    | .quota t m => if t = tag then some (price m) else none
    | _ => none

@[simp] theorem gates_append (price : Movement → Nat × Nat) (tag : String) (xs ys : List Event) :
    gates price tag (xs ++ ys) = gates price tag xs ++ gates price tag ys :=
  List.filterMap_append

theorem program_net (tag : String) (log : List Event) :
    (Demand.summarize (gates programGate tag log)).net =
      (total spend tag log : Int) + total returned tag log - total grant tag log := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    cases e
    case quota t m =>
      by_cases same : t = tag <;> cases m <;>
        simp [gates,programGate,same,Demand.seq,Demand.ofGate,
          units,spend,returned,grant] at ih ⊢ <;> omega
    all_goals simpa [gates,List.filterMap_cons,units] using ih

/-- During the issuing phase all caller debits add and there are no
refunds. During settlement all refunds add and there are no debits. -/
theorem caller_phase (tag : String) (log : List Event)
    (phase : total grant tag log = 0 ∨ total returned tag log = 0) :
    Demand.summarize (gates callerGate tag log) =
      Demand.ofGate (total grant tag log) (total returned tag log) := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    simp only [cons] at phase
    have tail := ih (by omega)
    cases e
    case quota t m =>
      by_cases same : t = tag
      · rw [show gates callerGate tag (.quota t m :: es) =
              (grant m,returned m) :: gates callerGate tag es by
            simp [gates,callerGate,same],
          Demand.summarize_cons,tail,Demand.ofGate_seq]
        simp only [cons,units,same,ite_true] at phase ⊢
        congr 1 <;> omega
      · simpa [gates,List.filterMap_cons,units,same] using tail
    all_goals simpa [gates,List.filterMap_cons,units] using tail

/-- All grant events precede the first settlement. In this order, peak
access is exactly the total grant, even if the caller gets it all back. -/
theorem caller_ordered {tag : String} {xs ys : List Event}
    (first : total returned tag xs = 0) (last : total grant tag ys = 0) :
    Demand.summarize (gates callerGate tag (xs ++ ys)) =
      Demand.ofGate (total grant tag (xs ++ ys)) (total returned tag (xs ++ ys)) := by
  rw [gates_append,Demand.summarize_append,caller_phase tag xs (.inr first),
    caller_phase tag ys (.inl last),Demand.ofGate_seq]
  simp [first,last]

end Lorenz.Store.Ledger
