import Lorenz.Plugin.Ports
import Lorenz.Plugin.Pipeline.Usage

/-!
# Reserving work for fallback publication

Charge the first stage once, before any pass can run. This leaves the
execution and scratch proofs intact. The original quote pays for the
first attempt, and the additional reserve covers later splits and calls.
-/
namespace Lorenz.Plugin.Delivery
open Scalar Lorenz.Stream

/-- Adding a constant merges the old constant coefficient, if present.
All remaining terms still refer to the same readers. -/
private theorem scoped_add {n : Nat} {p : Rates} (k : Nat) (ok : Rates.scoped n p) :
    Rates.scoped n (Rates.plus (Rates.lit k) p) := by
  unfold Rates.lit
  split
  · exact ok
  suffices Rates.scoped n (Polynomial.take [] p).2 from this
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨key,c⟩ := t
    simp only [Rates.scoped,List.all_cons,Bool.and_eq_true] at ok
    rw [Polynomial.take]
    split
    · exact ok.2
    · exact Bool.and_eq_true_iff.mpr ⟨ok.1,ih ok.2⟩

/-- Keep both prices together so the uniform bill stays the diagonal
of the published reader rates. Preserve the exact original at zero. -/
private def prices (k : Nat) (f : Func) :
    (w : Work f.readers f.params f.body) × Option (RateQuote f.body true f.readers.length w.bill) :=
  if k = 0 then ⟨f.work,f.bySteps⟩ else
  match f.bySteps with
  | none =>
    ⟨⟨f.work.bill.plus (.lit k),fun rs args n size => by
      rw [Loan.Bound.eval_plus]
      exact (f.work.valid rs args n size).trans (Usage.tick_mono (Nat.le_add_right ..))⟩,none⟩
  | some q =>
    let p := Rates.plus (Rates.lit k) q.rates
    ⟨⟨Rates.uniform p,fun rs args n size => by
      rw [Rates.uniform_eval,Rates.eval_plus,Rates.eval_lit,← Rates.uniform_eval,q.same]
      exact (f.work.valid rs args n size).trans (Usage.tick_mono (Nat.le_add_left ..))⟩,
     some ⟨p,scoped_add k q.inRange,rfl,fun len => by
       simp only [p,Rates.eval_plus,Rates.eval_lit]
       exact Nat.le_trans (q.covers len) (Nat.le_add_left ..)⟩⟩

def raiseEntry (k : Nat) (e : Entry) : Entry :=
  let p := prices k e.provider
  { e with provider := { e.provider with work := p.1, bySteps := p.2 } }

def raisePipeline (k : Nat) : Pipeline → Pipeline
  | .last e => .last (raiseEntry k e)
  | .more e t => .more (raiseEntry k e) t

variable (k : Nat) (e : Entry) (c : Pipeline) (ns : List Nat) (rs : Readers)
    (args : List Word) (b : Budget) (calls : Nat)

@[simp] theorem raiseEntry_zero : raiseEntry 0 e = e := rfl

@[simp] theorem raisePipeline_zero : raisePipeline 0 c = c := by cases c <;> rfl

@[simp] theorem rates_entry :
    (raiseEntry k e).provider.stepRates =
      e.provider.stepRates.map (Rates.plus (Rates.lit k)) := by
  simp only [raiseEntry,prices,Func.stepRates]
  cases k with
  | zero => cases e.provider.bySteps <;> rfl
  | succ k => cases e.provider.bySteps <;> rfl

@[simp] theorem cost_entry (n : Nat) :
    (raiseEntry k e).provider.cost n = e.provider.cost n + k := by
  simp only [raiseEntry,prices,Func.cost]
  split
  · next zero => rw [zero,Nat.add_zero]
  · cases e.provider.bySteps with
    | none => simp [Loan.Bound.eval]
    | some q =>
      simp only [Rates.uniform_eval,Rates.eval_plus,Rates.eval_lit]
      rw [← Rates.uniform_eval,q.same,Nat.add_comm]

@[simp] theorem costAt_entry :
    (raiseEntry k e).provider.costAt ns = e.provider.costAt ns + k := by
  unfold Func.costAt
  rw [rates_entry]
  cases e.provider.stepRates with
  | none => exact cost_entry k e _
  | some p => simp [amount,Rates.atLengths,Rates.eval_plus,Rates.eval_lit,Nat.add_comm]

@[simp] theorem maxCost_entry : (raiseEntry k e).maxCost = e.maxCost + k := by
  unfold Entry.maxCost Caps.maxCost
  change (if e.caps = [] then _ else _) = _
  split
  · exact cost_entry k e _
  · exact costAt_entry k e _

@[simp] theorem width_entry : (raiseEntry k e).provider.widthAt ns = e.provider.widthAt ns := rfl

@[simp] theorem handoff_entry :
    (raiseEntry k e).handoffWidth ns args = e.handoffWidth ns args := rfl

@[simp] theorem pass_entry :
    (raiseEntry k e).provider.pass rs args = e.provider.pass rs args := rfl

@[simp] theorem offer_entry : (raiseEntry k e).offer rs args = e.offer rs args := rfl

@[simp] theorem sized_pipeline : (raisePipeline k c).Sized ↔ c.Sized := by cases c <;> rfl

@[simp] theorem limit_pipeline : (raisePipeline k c).limit = c.limit := by cases c <;> rfl

@[simp] theorem caps_pipeline : (raisePipeline k c).caps = c.caps := by cases c <;> rfl

@[simp] theorem passes_pipeline : (raisePipeline k c).passes rs args = c.passes rs args := by
  cases c <;> rfl

@[simp] theorem offer_pipeline : (raisePipeline k c).offer rs args = c.offer rs args := by
  cases c <;> rfl

@[simp] theorem quote_entry :
    (raiseEntry k e).quote ns = { e.quote ns with steps := (e.quote ns).steps + k } := by
  simp only [Entry.quote,costAt_entry,width_entry,Nat.add_right_comm _ k 4]

@[simp] theorem amounts_pipeline :
    (raisePipeline k c).amounts ns args = ((c.amounts ns args).1 + k,(c.amounts ns args).2) := by
  cases c <;> simp only [raisePipeline,Pipeline.amounts,costAt_entry,handoff_entry,
    Nat.add_right_comm _ k] <;> rfl

@[simp] theorem quote_pipeline :
    (raisePipeline k c).quote ns args =
      { c.quote ns args with steps := (c.quote ns args).steps + k } := by
  have count : (raisePipeline k c).stages = c.stages := by cases c <;> rfl
  simp only [Pipeline.quote,amounts_pipeline,count,Nat.add_right_comm _ k]

private theorem funded {A B : Prop} {n s : Nat} :
    (A ∧ n + k ≤ s ∧ B) ↔ (A ∧ n ≤ s ∧ B) ∧ n + k ≤ s :=
  ⟨fun ⟨a,h,b⟩ => ⟨⟨a,Nat.le_trans (Nat.le_add_right ..) h,b⟩,h⟩,
   fun ⟨⟨a,_,b⟩,h⟩ => ⟨a,h,b⟩⟩

theorem admitted_entry :
    (raiseEntry k e).admitted ns b = true ↔
      e.admitted ns b = true ∧ (e.quote ns).steps + k ≤ b.steps := by
  rw [Entry.admitted_iff,Entry.admitted_iff,costAt_entry,Nat.add_right_comm _ k 4]
  exact funded k

theorem admitted_pipeline :
    (raisePipeline k c).admitted ns args b = true ↔
      c.admitted ns args b = true ∧ (c.quote ns args).steps + k ≤ b.steps := by
  rw [Pipeline.admitted_iff,Pipeline.admitted_iff,quote_pipeline,limit_pipeline,caps_pipeline]
  exact funded k

/-- An admitted first attempt uses precisely the original work and space. -/
theorem usage_entry_eq (gate : (raiseEntry k e).admitted (sizes rs) b = true) :
    (raiseEntry k e).usage rs args b calls = e.usage rs args b calls := by
  simp only [Entry.usage,gate,((admitted_entry ..).mp gate).1,ite_true,pass_entry]

theorem usage_pipeline_eq (gate : (raisePipeline k c).admitted (sizes rs) args b = true) :
    (raisePipeline k c).usage rs args b calls = c.usage rs args b calls := by
  simp only [Pipeline.usage,gate,((admitted_pipeline ..).mp gate).1,ite_true,passes_pipeline]

def extendUsage (u : Usage) (extra : Nat) := u.seq (.tick extra)

private theorem extend_bound {u : Usage} {q r : Budget} {extra : Nat}
    (add : r = { q with steps := q.steps + k })
    (charged : u.Le ⟨.ofGate q.steps 0,.ofGate q.cells q.cells,.ofGate q.frames q.frames⟩)
    (fee : extra ≤ k) (paid : r.steps ≤ b.steps ∧ r.cells ≤ b.cells ∧ r.frames ≤ b.frames) :
    let v := extendUsage u extra
    v.Le ⟨.ofGate r.steps 0,.ofGate r.cells r.cells,.ofGate r.frames r.frames⟩ ∧ v.Fits b := by
  let ceiling : Usage := ⟨.ofGate r.steps 0,.ofGate r.cells r.cells,.ofGate r.frames r.frames⟩
  have le : (extendUsage u extra).Le ceiling := by
    subst r
    simpa only [ceiling,extendUsage,Usage.tick,Usage.seq,Demand.ofGate_seq,Demand.seq_zero,
      Demand.valid_ofGate,Nat.sub_zero,Nat.zero_sub,Nat.add_zero] using
      Usage.seq_mono charged (Usage.tick_mono fee)
  exact ⟨le,Usage.Fits.mono (v := ceiling) paid le⟩

theorem usage_entry {extra : Nat} (gate : (raiseEntry k e).admitted (sizes rs) b = true)
    (fee : extra ≤ k) :
    let q := (raiseEntry k e).quote (sizes rs)
    let u := extendUsage (e.usage rs args b calls) extra
    u.Le ⟨.ofGate q.steps 0,.ofGate q.cells q.cells,.ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  exact extend_bound k b (quote_entry k e _) (e.usage_bounded rs args b calls).1 fee
    (((raiseEntry k e).admitted_iff _ _).mp gate).2

theorem usage_pipeline {extra : Nat}
    (gate : (raisePipeline k c).admitted (sizes rs) args b = true) (fee : extra ≤ k) :
    let q := (raisePipeline k c).quote (sizes rs) args
    let u := extendUsage (c.usage rs args b calls) extra
    u.Le ⟨.ofGate q.steps 0,.ofGate q.cells q.cells,.ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  exact extend_bound k b (quote_pipeline k c _ args) (c.usage_bounded rs args b calls).1 fee
    (((raisePipeline k c).admitted_iff _ _ _).mp gate).2

end Lorenz.Plugin.Delivery
