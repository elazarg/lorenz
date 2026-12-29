import Proofs.Worker
import Lorenz.Proof.Client

/-!
# A public price for each possible delivered prefix

This theorem uses the signature of the two-message wrapper itself.
A replacement need not call the single-message worker to satisfy it.
-/
namespace Lorenz.Library.SendPair
open Named Static Store Fact Worker

def files : Named.Source := ⟨"pair.lorlib",
  [("worker.lorlib", Worker.source), ("pair.lorlib", include_str "../examples/quotas/pair.lorlib")]⟩

def sendPair := vproc "sendPair" from files
abbrev Result := Sum Job (Sum Job Job)

def count : Result → Nat
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

def job : Result → Job
  | .inl j | .inr (.inl j) | .inr (.inr j) => j

/-- Exactly the charged prefix is appended. With sufficient spare
capacity the only constraint on the prefix length is the credit. -/
def Outcome (j : Job) (x y : Word) (r : Result) (paid : Nat) : Prop :=
  paid = count r ∧
  (job r).1.balance + paid = j.1.balance ∧
  (job r).2.data = j.2.data ++ [x,y].take paid ∧
  j.2.spare - paid ≤ (job r).2.spare ∧
  min 2 (min j.1.balance j.2.spare) ≤ paid ∧ paid ≤ min 2 j.1.balance

private def view (j : Job) : Tree :=
  .pair (.atom j.1.balance) (.pair (.atom j.2.spare) (.words j.2.data))

private theorem fromClauses (j : Job) (x y : Word) (r : Result) (paid : Nat)
    (facts : Satisfies sendPair.api.clauses
      ((layout sendPair.api.params).measure.view (j,x,y,()))
      ((layout sendPair.api.results).measure.view (r,())))
    (balance : (layout sendPair.api.results).measure.units (r,()) "Calls" + paid = j.1.balance) :
    Outcome j x y r paid := by
  rw [lorenz_clauses sendPair] at facts
  let arg : Tree := .pair (view j) (.pair (.atom x.toNat) (.pair (.atom y.toNat) (.atom 0)))
  rcases r with next | (next | next) <;>
    change next.1.balance + 0 + 0 + paid = j.1.balance at balance
  · change Satisfies _ arg (.pair (.inl (view next)) (.atom 0)) at facts
    simp [Satisfies,arg,view,Clause.Holds,Guard.Met,Direction.holds,Clause.Guarantee,
      Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
    have cost : paid = 2 := by omega
    simp only [Outcome,job,count]
    refine ⟨cost,by omega,?_,by omega,by omega,by omega⟩
    simp [cost]
    grind
  · change Satisfies _ arg (.pair (.inr (.inl (view next))) (.atom 0)) at facts
    simp [Satisfies,arg,view,Clause.Holds,Guard.Met,Direction.holds,Clause.Guarantee,
      Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
    have cost : paid = 1 := by omega
    simp only [Outcome,job,count]
    refine ⟨cost,by omega,?_,by omega,by omega,by omega⟩
    simp [cost]
    grind
  · change Satisfies _ arg (.pair (.inr (.inr (view next))) (.atom 0)) at facts
    simp [Satisfies,arg,view,Clause.Holds,Guard.Met,Direction.holds,Clause.Guarantee,
      Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
    have cost : paid = 0 := by omega
    simp only [Outcome,job,count]
    refine ⟨cost,by omega,?_,by omega,by omega,by omega⟩
    simp [cost]
    grind

theorem certified (f : sendPair.api.Implementation) (j : Job) (x y : Word) (s : Nat) :
    let input : sendPair.api.Input := (j,x,y,())
    Outcome j x y (f.code.run sem input s).1.1
      (Ledger.total Ledger.spend "Calls" (f.code.history sem observe input s)) :=
  fromClauses j x y _ _ (f.facts (j,x,y,()) s) (f.conserves (j,x,y,()) s "Calls")

/-- From the imported Lorenz texts through cancellation, release and settlement.
Private releases before the result are allowed under substitution. -/
def client : Source := ⟨"pair.lor",
  files.files ++ [("pair.lor", include_str "../examples/quotas/pair.lor")]⟩

def bill : Claim := ⟨⟨53,16,2⟩,.exact [[17,23]],[("Calls",.exact 2)]⟩

theorem delivered : ∃ x : client.Client,
    Source.Guarantees x [("Calls",2)] bill (.suffix [[17,23]]) := by
  apply Source.checkPool_sound
  decide +kernel

end Lorenz.Library.SendPair
