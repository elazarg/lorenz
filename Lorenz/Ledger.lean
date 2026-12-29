import Lorenz.SourceClaims
import Lorenz.Accounts

/-! Relate the body transfers to a parsed pool and its receipt. -/
namespace Lorenz.Named
open Static Store Ledger

namespace Grant

def amountFor (tag : String) (gs : List Grant) : Nat :=
  (gs.map fun g => if g.tag = tag then g.amount else 0).sum

theorem supply_totals (gs : List Grant) (env : Providers) (s : Nat) (tag : String) :
    let es := ((supply gs).link env).history sem observe () s
    total grant tag es = amountFor tag gs ∧ total returned tag es = 0 := by
  induction gs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    simp only [supply, Block.seq, Block.unit, Block.prim, Block.first, Block.second, Block.swap,
      Block.leaf, Prog.history, List.nil_append, List.append_nil, observe, Option.toList_some,
      List.cons_append, cons, units, grant, returned, Prog.run, ite_self, Nat.zero_add]
    simp only [amountFor,List.map_cons,List.sum_cons] at ih ⊢
    exact ⟨congrArg (_ + ·) (ih _).1,(ih _).2⟩

theorem recover_totals (gs : List Grant) (env : Providers) (x : Value (fields gs)) (s : Nat)
    (tag : String) :
    let es := ((recover gs).link env).history sem observe x s
    total grant tag es = 0 ∧ total returned tag es = (layout (fields gs)).measure.units x tag := by
  induction gs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨q,x⟩ := x
    simp only [recover, Block.seq, Block.ununit, Block.prim, Block.first, Block.swap,
      Block.leaf, Prog.history, List.nil_append, observe, Option.toList_some,
      List.cons_append, cons, units, grant, returned, ite_self, Nat.zero_add]
    exact ⟨(ih _ _).1,congrArg ((if g.tag = tag then q.balance else 0) + ·) (ih _ _).2⟩

end Grant

/-- The point where the application has returned all live grants,
just before the caller receives the final balances. -/
def Enclosed.work (p : Enclosed) : Code .unit (layout (Grant.fields p.grants)) :=
  .seq (Grant.supply p.grants) p.body

theorem Enclosed.transfers (p : Enclosed) (env : Providers) (s : Nat) (tag : String) :
    let es := (p.program.link env).history sem observe () s
    let y := ((p.work.link env).run sem () s).1
    total grant tag es = Grant.amountFor tag p.grants ∧
    total returned tag es = (layout (Grant.fields p.grants)).measure.units y tag := by
  have inside (x : Value (Grant.fields p.grants)) (t : Nat) :=
    ((p.body.shaped env).accounts x t tag).localOnly
      ((p.body.allowed_ok env .pool).trans p.internal)
  obtain ⟨_ | ⟨g,gs⟩,body,ok⟩ := p
  · exact inside () s
  · have first := Grant.supply_totals (g :: gs) env s tag
    have last (x t) := Grant.recover_totals (g :: gs) env x t tag
    simp only [program, work, Block.seq, Prog.history, Ledger.append]
    constructor
    · erw [first.1, (inside _ _).1, (last _ _).1, Nat.zero_add, Nat.add_zero]
    · erw [first.2, (inside _ _).2, (last _ _).2, Nat.zero_add, Nat.zero_add]
      rfl

/-- All grants come from the declared list. Every unspent unit returns to
the caller. This holds even when the chosen storage path is underfunded. -/
theorem Enclosed.settles (p : Enclosed) (env : Providers) (s : Nat) (tag : String) :
    let es := (p.program.link env).history sem observe () s
    total grant tag es = Grant.amountFor tag p.grants ∧
    total spend tag es + total returned tag es = Grant.amountFor tag p.grants := by
  have h := ((p.program.shaped env).accounts () s tag).balance
  simp only [unitSize,Nat.zero_add] at h
  have given := (p.transfers env s tag).1
  exact ⟨given,h.symm.trans given⟩

theorem Enclosed.program_replay (p : Enclosed) (env : Providers) (s : Nat) (tag : String) :
    Demand.replay (gates programGate tag ((p.program.link env).history sem observe () s)) 0 =
      some 0 :=
  ((p.program.shaped env).accounts () s tag).replay

/-- The initial grant is the caller's peak and the observed spending its
net debit. This is the same Demand used for steps, cells and frames. -/
theorem Enclosed.caller_demand (p : Enclosed) (env : Providers) (s : Nat) (tag : String) :
    let es := (p.program.link env).history sem observe () s
    Demand.summarize (gates callerGate tag es) =
      ⟨Grant.amountFor tag p.grants, total spend tag es⟩ := by
  intro es
  suffices d : Demand.summarize (gates callerGate tag es) =
      Demand.ofGate (total grant tag es) (total returned tag es) by
    obtain ⟨given,paid⟩ := p.settles env s tag
    rw [d]
    simp only [Demand.ofGate,Demand.mk.injEq,es]
    exact ⟨given,by omega⟩
  have inside (x : Value (Grant.fields p.grants)) (t : Nat) :=
    ((p.body.shaped env).accounts x t tag).localOnly
      ((p.body.allowed_ok env .pool).trans p.internal)
  unfold es
  obtain ⟨_ | ⟨g,gs⟩,body,ok⟩ := p
  · exact caller_phase tag _ (.inl (inside () s).1)
  · have first := Grant.supply_totals (g :: gs) env s tag
    have last (x t) := Grant.recover_totals (g :: gs) env x t tag
    simp only [program, Block.seq, Prog.history]
    apply caller_ordered first.2
    rw [Ledger.append]
    erw [(inside _ _).1,(last _ _).1]

/-- From the exact successful parse to the grants, the program and the
accounting law for every possible relinking of its procedure calls. -/
theorem Parsed.quotas {root : Modules.Project} (p : Parsed root) :
    ∃ tokens body input, root.tail = "pool" :: tokens ∧
      headerAndBody tokens = .ok (p.claim,body) ∧
      Grant.parse.run body root.site.report = .ok (p.pool.grants,input) ∧
      ∀ env s tag, let es := (p.block.link env).history sem observe () s
        total grant tag es = Grant.amountFor tag p.pool.grants ∧
        total spend tag es + total returned tag es = Grant.amountFor tag p.pool.grants := by
  obtain ⟨tokens,body,ht,hb,hp⟩ := p.origin
  obtain ⟨input,hg⟩ := enclose_grants hp
  exact ⟨tokens,body,input,ht,hb,hg,p.pool.settles⟩

/-- Read the grants from the parsed header and the charges from the
metered receipt. No prefix of the log can spend beyond a declared grant. -/
theorem Parsed.receipt_quotas {root : Modules.Project} (p : Parsed root) {s : Nat}
    (r : Evaluate.Receipt p.block.code () s) :
    ∃ tokens body gs input, root.tail = "pool" :: tokens ∧
      headerAndBody tokens = .ok (p.claim,body) ∧
      Grant.parse.run body root.site.report = .ok (gs,input) ∧
      ∀ tag, total grant tag r.log = Grant.amountFor tag gs ∧
        ((report r.log).lookup tag).getD 0 + total returned tag r.log = Grant.amountFor tag gs ∧
        ∀ es, es <+: r.log → total spend tag es ≤ Grant.amountFor tag gs := by
  obtain ⟨tokens,body,input,ht,hb,hg,settles⟩ := p.quotas
  refine ⟨tokens,body,p.pool.grants,input,ht,hb,hg,?_⟩
  intro tag
  have h := settles .original s tag
  simp only [p.block.original,r.exactLog] at h
  rw [report_total]
  refine ⟨h.1,h.2,?_⟩
  rintro es ⟨tail,eq⟩
  rw [← h.2, ← eq, Ledger.append]
  omega

end Lorenz.Named
