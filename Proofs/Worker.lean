import Lorenz.Proof
import Lorenz.Ledger

/-! A payment is committed exactly when a message is delivered. -/
namespace Lorenz.Library.Worker
open Named Static Store

def source := include_str "../examples/quotas/worker.lorlib"
def send := vproc "send" from source

abbrev Job := Quota "Calls" × Buffer

/-- The live one-unit fee occupies a cell during the reservation.
On refusal the caller recovers the entire job, including capacity. -/
def Outcome (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) : Sum Job Job → Prop
  | .inl (rest,out) => 1 ≤ q.balance ∧ b.required 1 ≤ s - 1 ∧
      rest.balance + 1 = q.balance ∧ out.data = b.data ++ [v]
  | .inr old => old = (q,b) ∧ (q.balance = 0 ∨ s - 1 < b.required 1)

def law : send.api.Law := fun ((q,b),v,_) s (out,_) => Outcome q b v s out

theorem certified : send.api.certifies law send.provider := by
  apply send.certify
  rintro ⟨⟨(q : Quota "Calls"),(b : Buffer)⟩,(v : Word),_⟩ s
  lorenz_cases
  cases splitEq : q.split 1 with
  | inl parts =>
    obtain ⟨rest,part⟩ := parts
    obtain ⟨enough,remaining,_⟩ := Quota.split_iff.mp splitEq
    simp only [Sum.elim_inl]
    apply b.reserve_cases 1 (s - 1)
    · intro p space ok
      refine ⟨enough,space,?_,?_⟩
      · rw [remaining,Nat.sub_add_cancel enough]
      · obtain ⟨same,width,_⟩ := Buffer.ready_spec ok
        simp [write, same, width]
    · intro short
      exact ⟨congrArg (·,b) (Quota.restore splitEq),Or.inr short⟩
  | inr old =>
    obtain ⟨short,rfl⟩ := Quota.refused_iff.mp splitEq
    exact ⟨rfl,Or.inl (by omega)⟩

private theorem price (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat)
    (out : Sum Job Job) (paid : Nat) (ok : Outcome q b v s out)
    (balance : (layout send.api.results).measure.units (out,()) "Calls" + paid =
      (layout send.api.params).measure.units ((q,b),v,()) "Calls") :
    paid = if 1 ≤ q.balance ∧ b.required 1 ≤ s - 1 then 1 else 0 := by
  rcases out with ⟨rest,buf⟩ | old
  · obtain ⟨enough,space,remaining,_⟩ := ok
    change rest.balance + 0 + 0 + paid = q.balance + 0 + (0 + 0) at balance
    simp [enough,space]
    omega
  · obtain ⟨rfl,short⟩ := ok
    change q.balance + 0 + 0 + paid = q.balance + 0 + (0 + 0) at balance
    split <;> omega

def charged (f : send.api.Implementation) (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) :=
  Ledger.total Ledger.spend "Calls" (f.code.history sem observe ((q,b),v,()) s)

/-- A success adds exactly the requested message at a cost of one.
A refusal restores the worker, including spare capacity. -/
def PublicOutcome (q : Quota "Calls") (b : Buffer) (v : Word)
    (result : Sum Job Job) (paid : Nat) : Prop :=
  match result with
  | .inl (rest,out) => paid = 1 ∧ rest.balance + 1 = q.balance ∧
      out.data = b.data ++ [v] ∧ b.spare - 1 ≤ out.spare
  | .inr old => paid = 0 ∧ old = (q,b) ∧ (q.balance = 0 ∨ b.spare = 0)

theorem sameBuffer {a b : Buffer} (data : a.data = b.data) (room : a.spare = b.spare) :
    a = b := by
  rcases a with ⟨xs,m,hm⟩
  rcases b with ⟨ys,n,hn⟩
  simp only [Buffer.spare] at *
  subst ys
  have : m = n := by omega
  cases this
  rfl

open Fact in
private def observeJob (q : Quota "Calls") (b : Buffer) : Tree :=
  .pair (.atom q.balance) (.pair (.atom b.spare) (.words b.data))

open Fact in
private theorem publicLaw (q : Quota "Calls") (b : Buffer) (v : Word)
    (result : Sum Job Job) (paid : Nat)
    (facts : Satisfies send.api.clauses
      ((layout send.api.params).measure.view ((q,b),v,()))
      ((layout send.api.results).measure.view (result,())))
    (balance : (layout send.api.results).measure.units (result,()) "Calls" + paid = q.balance) :
    PublicOutcome q b v result paid := by
  rw [lorenz_clauses send] at facts
  rcases result with ⟨rest,out⟩ | ⟨rest,out⟩ <;>
    change rest.balance + 0 + 0 + paid = q.balance at balance
  · change Satisfies _ (.pair (observeJob q b) (.pair (.atom v.toNat) (.atom 0)))
      (.pair (.inl (observeJob rest out)) (.atom 0)) at facts
    simp [Satisfies,observeJob,Clause.Holds,Guard.Met,Direction.holds,
      Clause.Guarantee,Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
    simp only [PublicOutcome]
    refine ⟨by omega,by omega,?_,by omega⟩
    obtain ⟨_,_,_,_,_,⟨appended,_⟩,_⟩ := facts
    exact appended
  · change Satisfies _ (.pair (observeJob q b) (.pair (.atom v.toNat) (.atom 0)))
      (.pair (.inr (observeJob rest out)) (.atom 0)) at facts
    simp [Satisfies,observeJob,Clause.Holds,Guard.Met,Direction.holds,
      Clause.Guarantee,Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
    simp only [PublicOutcome,Prod.mk.injEq]
    refine ⟨by omega,⟨?_,sameBuffer ?_ (by omega)⟩,by omega⟩
    · cases q
      cases rest
      simp at *
      omega
    · obtain ⟨_,_,_,_,_,_,_,same⟩ := facts
      exact same

/-- The result tag determines the actual debit of every implementation
that meets the exported clauses. This requires no additional law. -/
theorem publicOutcome (f : send.api.Implementation) (q : Quota "Calls")
    (b : Buffer) (v : Word) (s : Nat) :
    PublicOutcome q b v (f.code.run sem ((q,b),v,()) s).1.1 (charged f q b v s) :=
  publicLaw q b v _ _ (f.facts ((q,b),v,()) s) (f.conserves ((q,b),v,()) s "Calls")

/-- The strong law is about the returned value alone. Conservation then
determines the actual spending in the trace of *any* such provider. -/
theorem payment (f : send.api.Implementation) (implements : f.realizes law)
    (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) :
    charged f q b v s =
      if 1 ≤ q.balance ∧ b.required 1 ≤ s - 1 then 1 else 0 := by
  have h := implements ((q,b),v,()) s
  have balance := f.conserves ((q,b),v,()) s "Calls"
  exact price q b v s _ _ h balance

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem original : send.assumes .original law := send.originalLaw certified

theorem send_payment (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) :
    charged (send.body.selected .original) q b v s =
      if 1 ≤ q.balance ∧ b.required 1 ≤ s - 1 then 1 else 0 :=
  payment (send.body.selected .original) original q b v s

end Lorenz.Library.Worker
