import Lorenz.Pricing

/-!
# Storage reused by a counted loop

An array owns a header and a backing block. A saved word or a quota
owns just one fixed cell. The fixed part can change at a choice, but
it is bounded at every visit by the same type. Hold the difference
between the two extremes in reserve once across the entire loop.
-/
namespace Lorenz.Static
open Store

structure Storage where
  least : Nat
  most : Nat
  arrays : Bool
  deriving Repr, DecidableEq

def Kind.storage : Kind → Storage
  | .unit | .word | .writer => ⟨0,0,false⟩
  | .saved | .quota _ => ⟨1,1,false⟩
  | .buffer | .pending => ⟨1,1,true⟩
  | .sealed _ k => k.storage
  | .pair a b =>
    let x := a.storage
    let y := b.storage
    ⟨x.least + y.least, x.most + y.most, x.arrays || y.arrays⟩
  | .sum a b =>
    let x := a.storage
    let y := b.storage
    ⟨min x.least y.least, max x.most y.most, x.arrays || y.arrays⟩

theorem Kind.storage_bounds (k : Kind) (a : k.denote) :
    k.storage.least + k.measure.capacity a ≤ k.measure.cells a ∧
    k.measure.cells a ≤ k.storage.most + k.measure.capacity a ∧
    (k.storage.arrays = false →
      k.measure.capacity a + k.measure.phi a + k.measure.size a = 0) := by
  induction k with
  | unit | word | writer | saved | quota => exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ => rfl⟩
  | buffer | pending => exact ⟨Nat.le_refl _,Nat.le_refl _,fun bad => nomatch bad⟩
  | sealed _ _ ih => exact ih a
  | pair k l left right =>
    have b := left a.1
    have c := right a.2
    simp only [storage,measure,Static.pair,Bool.or_eq_false_iff]
    refine ⟨by omega,by omega,fun h => ?_⟩
    have := b.2.2 h.1
    have := c.2.2 h.2
    omega
  | sum k l left right =>
    cases a with
    | inl a =>
      have h := left a
      simp only [storage,measure,Static.sum,Sum.elim_inl,Bool.or_eq_false_iff]
      exact ⟨by omega,by omega,fun off => h.2.2 off.1⟩
    | inr a =>
      have h := right a
      simp only [storage,measure,Static.sum,Sum.elim_inr,Bool.or_eq_false_iff]
      exact ⟨by omega,by omega,fun off => h.2.2 off.2⟩

def Storage.spread (f : Storage) : Nat := f.most - f.least

/-- With a reserve for unused fixed cells, only backing capacity,
potential and logical size affect the net bound. -/
def Kind.reserve (k : Kind) (a : k.denote) : Nat :=
  k.storage.most + k.measure.capacity a - k.measure.cells a

theorem Kind.reserve_le (k : Kind) (a : k.denote) : k.reserve a ≤ k.storage.spread := by
  have := (k.storage_bounds a).1
  unfold reserve Storage.spread
  omega

private def credit (k : Kind) (a : k.denote) :=
  k.measure.phi a + k.measure.size a + k.reserve a

/-- Zero growth suffices even when buffers shrink. A growing visit
pays at most twice the growth for backing plus potential and once
for length. The direct peak always remains available. -/
def Storage.visit (f : Storage) (u : Allowance) : Demand :=
  let change := if f.arrays then 3*u.growth else 0
  ⟨max u.plan.cells.peak change, change⟩

theorem Storage.visit_valid (f : Storage) (u : Allowance) : (f.visit u).Valid := by
  simp only [Demand.Valid, visit]
  omega

def Storage.cells (f : Storage) (u : Allowance) (visits : Nat) : Demand :=
  (Demand.ofGate f.spread 0).seq ((f.visit u).times visits)

/-- A conservative upper bound can be combined with any earlier one. -/
def Storage.price (f : Storage) (u : Allowance) (visits : Nat) : Allowance :=
  let base := u.times visits
  { base with plan := { base.plan with cells := base.plan.cells.meet (f.cells u visits) } }

variable {k : Kind} {p : Prog Op k.denote k.denote} {u : Allowance}

/-- The per-visit bound replaces only the fixed cell allowance. Quoting
this plan still adds the width charge to both peak and net. -/
private def Storage.visitPlan (f : Storage) (u : Allowance) : Offer :=
  { u.plan with cells := f.visit u }

private theorem visit_paid (h : PriceBound k.measure k.measure p u)
    (shape : Shape k.measure k.measure p) (a : k.denote) (s n : Nat)
    (room : k.measure.size a + u.growAt (k.measure.size a) ≤ n) :
    let r := p.run sem a s
    k.measure.size r.1 ≤ k.measure.size a + u.growAt (k.measure.size a) ∧
    Funded (credit k a) (credit k r.1) r.2.cells
      ((k.storage.visitPlan u).quote (u.width.eval (k.measure.size a)) n).cells := by
  obtain ⟨⟨growth,backing⟩,_,cell,_⟩ := h.paid a s n room
  refine ⟨growth,?_⟩
  have balance := (shape.balanced a s).1
  have before := k.storage_bounds a
  have after := k.storage_bounds (p.run sem a s).1
  cases eq : k.storage.arrays <;>
    simp only [eq, Bool.false_eq_true, ite_true, ite_false, true_implies, Funded, credit,
      Kind.reserve, Storage.visitPlan, Storage.visit, Allowance.growAt, Allowance.quote,
      Offer.quote] at * <;> omega

private theorem repeat_paid (h : PriceBound k.measure k.measure p u)
    (shape : Shape k.measure k.measure p) (visits : Nat) (a : k.denote) (s n : Nat)
    (room : k.measure.size a + (u.times visits).growAt (k.measure.size a) ≤ n) :
    let r := Prog.iter (p.run sem) visits a s
    Funded (credit k a) (credit k r.1) r.2.cells
      (((k.storage.visitPlan u).times visits).quote
        ((u.times visits).width.eval (k.measure.size a)) n).cells := by
  induction visits generalizing a s with
  | zero =>
    simp only [Allowance.times, Width.eval_times_zero, Offer.quote_times_zero]
    exact Funded.refl ..
  | succ count ih =>
    have base := u.grow_times count (s := k.measure.size a) (Nat.le_refl _)
    obtain ⟨grow,step⟩ := visit_paid h shape a s n (by omega)
    have next := u.grow_times count grow
    have rest := ih (p.run sem a s).1 ((p.run sem a s).2.cells.remaining s) (by omega)
    simp only [Allowance.times, Width.times_succ, Offer.quote_times_succ]
    exact (step.seq rest).weaken
      (Offer.quote_seq _ _ n (u.width_seq (u.times count) grow)).2.1

theorem PriceBound.reuse (h : PriceBound k.measure k.measure p u)
    (shape : Shape k.measure k.measure p) (visits : Nat) :
    PriceBound k.measure k.measure (.loop visits p) (k.storage.price u visits) := by
  have base := h.times visits
  have valid := (Demand.valid_ofGate k.storage.spread 0).seq
    ((k.storage.visit_valid u).times visits)
  refine ⟨base.cells.meet valid, base.frames, fun a s n room => ?_⟩
  obtain ⟨grown,work,old,frames⟩ := base.paid a s n room
  refine ⟨grown,work,?_,frames⟩
  have loop := repeat_paid h shape visits a s n room
  have slack := k.reserve_le a
  simp only [Funded, Storage.price, Storage.cells, Storage.visitPlan, credit, Prog.run,
    Allowance.quote, Allowance.times, Offer.quote, Offer.times, Demand.meet, Demand.seq,
    Demand.ofGate] at old loop ⊢
  omega

end Lorenz.Static
