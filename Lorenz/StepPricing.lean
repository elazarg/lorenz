import Lorenz.StepAnalysis
import Lorenz.Pricing

/-!
# Composing path-sensitive step prices

The ordinary estimate supplies the size bound and all non-step costs.
This proof follows only the alternatives carrying different step charges.
-/

namespace Lorenz.Static.StepAnalysis
open Fact Store Named PricedExit

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}
    {p : Providers → Prog Op α β} {q : Providers → Prog Op β γ} {u v : Allowance}
    {g : Nat → Nat}

/-- An imported refund can depend on the exit. The path query uses the
full width cap for its peak, leaving fixed step formulas unchanged. -/
private def ceiling (u : Allowance) : Loan.Bound :=
  if u.width.cap = 0 then u.plan.steps else u.plan.steps.plus (.lit (3*u.width.cap))

private theorem ceiling_ok (u : Allowance) (s n : Nat) :
    (u.quote s n).steps.Le (.ofGate ((ceiling u).eval n) 0) := by
  have := u.width.eval_le_cap s
  unfold ceiling
  split <;> simp only [Allowance.quote, Offer.quote, Demand.Le, Demand.ofGate,
    Loan.Bound.eval_plus, Loan.Bound.eval] <;> omega

def summary (paid : ∀ e, PriceBound i j (p e) u) (f : Flow)
    (describes : ∀ e a s, Describes f (i.view a) (j.view ((p e).run sem a s).1))
    (ds : List Debit := [])
    (terms : ∀ e a s, let r := (p e).run sem a s
      Debit.Paid ds (j.view r.1) (i.phi a) (j.phi r.1) r.2.steps :=
        by simp [Lorenz.Named.Debit.Paid]) :
    StepAnalysis i j p u.growAt where
  run := PricedExit.leaf f (StepBound.imported (ceiling u) ds)
  sound e a s n root m fuel rows left room known ok := by
    obtain ⟨out,mem,seen⟩ := describes e a s root m known
    simp only [PricedExit.leaf] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨_, List.mem_map.mpr ⟨_,mem,rfl⟩, seen,
      StepBound.imported_sound (ceiling u) n
        (((paid e).paid a s n room).2.1.weaken (ceiling_ok u _ n)) (terms e a s) seen⟩

def closed (p : Prog Op α β) (shape : Shape i j p) (f : Flow)
    (known : ∀ a s, Describes f (i.view a) (j.view (p.run sem a s).1)) :
    StepAnalysis i j (fun _ => p) (fun _ => (infer p).growth) :=
  summary (u := costOf p) (fun _ => .ofShape shape) f (fun _ => known)

/-- A refusal releases the entire copy reserve. Quota splitting also
costs less when the comparison fails before creating a new owner. -/
private def primitiveDebits : {α β : Type} → Op α β → List Debit
  | _,_, .reserve _ | _,_, .request _ => [⟨[.inr],"right",2⟩]
  | _,_, .splitQuota _ => [⟨[.inr],"right",1⟩]
  | _,_, _ => []

private theorem reserveDebit (b : Buffer) (width s : Nat) :
    let j := sum pendingSize bufferSize
    let v := b.reserve width s
    Debit.Paid [⟨[.inr],"right",2⟩] (j.view v) b.stock.phi (j.phi v)
      (b.reserveUsage width s).steps := by
  simp only [Debit.Paid,List.mem_singleton,forall_eq]
  cases result : b.reserve width s with
  | inl => intro bad; contradiction
  | inr old =>
    obtain ⟨rfl,less⟩ := (Buffer.refused_iff ..).mp result
    intro _
    simp only [Buffer.required] at less
    split at less
    · omega
    · rename_i copy
      simp [sum,bufferSize,Buffer.reserveUsage,copy,Nat.not_le.mpr less,Demand.ofGate]
      <;> omega

private theorem primitivePaid (op : Op α β) (a : α) (s : Nat) :
    let r := sem op a s
    Debit.Paid (primitiveDebits op) ((outputSize op).view r.1)
      ((inputSize op).phi a) ((outputSize op).phi r.1) r.2.steps := by
  cases op
  case reserve w => exact reserveDebit a w s
  case request w => exact reserveDebit a.1 (min a.2.toNat w) s
  case splitQuota t =>
    rcases a with ⟨q,w⟩
    simp only [primitiveDebits, Debit.Paid, List.mem_singleton, forall_eq, sem, Quota.split]
    split
    · intro bad; contradiction
    · intro _; exact Int.le_refl _
  all_goals exact fun d mem => nomatch mem

def primitive (op : Op α β) :
    StepAnalysis (inputSize op) (outputSize op) (fun _ => .prim op) (costOf (.prim op)).growAt :=
  summary (u := costOf (.prim op)) (fun _ => .ofShape (.prim op)) (Transfer.primitive op)
    (fun _ => Transfer.primitive_ok op) (primitiveDebits op) (fun _ => primitivePaid op)

def seq (x : StepAnalysis i j p u.growAt) (y : StepAnalysis j k q v.growAt)
    (price : ∀ e, PriceBound i j (p e) u) :
    StepAnalysis i k (fun e => .seq (p e) (q e)) (u.seq v).growAt where
  run := PricedExit.seq x.run y.run
  sound e a s n root m fuel rows left room known ok := by
    simp only [PricedExit.seq, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨xs,more⟩,first,rest⟩ := ok
    have enough : i.size a + u.growAt (i.size a) ≤ n := by
      have := u.grow_seq v (s := i.size a) (Nat.le_refl _)
      omega
    obtain ⟨l,ml,seen,paid⟩ := x.sound e a s n root m fuel xs more enough known first
    obtain ⟨start,ys,stop,second,all⟩ := follow_mem rest l ml
    let result := (p e).run sem a s
    have grow : j.size result.1 ≤ i.size a + u.growAt (i.size a) :=
      ((price e).paid a s n enough).1.1
    have := u.grow_seq v grow
    obtain ⟨r,mr,seen',paid'⟩ := y.sound e result.1 (result.2.cells.remaining s) n root
      l.mark start ys stop (by omega) seen second
    exact ⟨l.after r, all r mr, seen', by
      rw [after,StepBound.eval_seq]
      exact paid.seq paid'⟩

def first (x : StepAnalysis i j p u.growAt) :
    StepAnalysis (pair i k) (pair j k) (fun e => .first (p e)) u.growAt where
  run := PricedExit.map (fun fuel m => x.run fuel m.fst) (fun m row => ⟨.pair row.mark m.snd,row.steps⟩)
  sound e a s n root m fuel rows left room known ok := by
    simp only [PricedExit.map, Option.map_eq_some_iff] at ok
    obtain ⟨⟨ys,more⟩,run,eq⟩ := ok
    cases eq
    simp only [pair] at room known
    have := u.grow_mono (Nat.le_add_right (i.size a.1) (k.size a.2))
    obtain ⟨v,mem,output,paid⟩ := x.sound e a.1 s n root m.fst fuel ys more (by omega) known.fst run
    refine ⟨_, List.mem_map.mpr ⟨v,mem,rfl⟩, ⟨output,known.snd⟩, ?_⟩
    simp only [Funded, Prog.run, pair] at *
    omega

def call (x : StepAnalysis i j p g) :
    StepAnalysis i j (fun e => .call (p e)) g where
  run := PricedExit.map x.run (fun _ row => ⟨row.mark,row.steps.dispatch⟩)
  sound e a s n root m fuel rows left room known ok := by
    simp only [PricedExit.map, Option.map_eq_some_iff] at ok
    obtain ⟨⟨ys,more⟩,run,eq⟩ := ok
    cases eq
    obtain ⟨v,mem,output,paid⟩ := x.sound e a s n root m fuel ys more room known run
    refine ⟨_, List.mem_map.mpr ⟨v,mem,rfl⟩, output, ?_⟩
    rw [StepBound.dispatch, StepBound.eval_seq, StepBound.eval_full]
    exact (Funded.refl _ _).seq paid

/-- A known tag selects one continuation. Opaque input must pay for
both possibilities in the analysis, even if the bodies look alike. -/
def branch {p : Providers → Prog Op α γ} (x : StepAnalysis i k p u.growAt)
    (y : StepAnalysis j k q v.growAt) :
    StepAnalysis (sum i j) k (fun e => .branch (p e) (q e)) (u.join v).growAt where
  run := PricedExit.branch x.run y.run
  sound e a s n root m fuel rows left room known ok := by
    cases a with
    | inl a =>
      have size : i.size a + u.growAt (i.size a) ≤ n := by
        have := u.grow_join v (i.size a)
        simp only [sum, Sum.elim_inl] at room
        omega
      change Holds root m (.inl (i.view a)) at known
      cases m <;> simp only [Holds] at known <;> try contradiction
      case inl u => exact x.sound e a s n root u fuel rows left size known ok
      case unknown =>
        simp only [PricedExit.branch, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
        obtain ⟨⟨xs,more⟩,l,⟨ys,stop⟩,_,both⟩ := ok
        simp only [combine] at both
        split at both <;> try contradiction
        cases both
        obtain ⟨v,mem,post⟩ := x.sound e a s n root .unknown fuel xs more size trivial l
        exact ⟨v,List.mem_append_left _ mem,post⟩
    | inr a =>
      have size : j.size a + v.growAt (j.size a) ≤ n := by
        have := u.grow_join v (j.size a)
        simp only [sum, Sum.elim_inr] at room
        omega
      change Holds root m (.inr (j.view a)) at known
      cases m <;> simp only [Holds] at known <;> try contradiction
      case inr u => exact y.sound e a s n root u fuel rows left size known ok
      case unknown =>
        simp only [PricedExit.branch, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
        obtain ⟨⟨xs,more⟩,_,⟨ys,stop⟩,r,both⟩ := ok
        simp only [combine] at both
        split at both <;> try contradiction
        cases both
        obtain ⟨v,mem,post⟩ := y.sound e a s n root .unknown more ys left size trivial r
        exact ⟨v,List.mem_append_right _ mem,post⟩

/-- Start without assuming a particular input or exit tag. Use the
ordinary step proof directly when it suffices and no refund was declared. -/
def verify (x : StepAnalysis i j p g) (ordinary : Bool) (limit : Loan.Bound)
    (ds : List Debit) : Bool :=
  if ordinary && ds.isEmpty then true else
    match x.run 16384 .unknown with
    | none => false
    | some (rows,_) =>
      rows.all fun r =>
        (ordinary || (r.steps.peak.fits limit && r.steps.net.fits limit)) &&
        ds.all fun d => d.check r.mark r.steps.net

theorem verify_sound (x : StepAnalysis i j p g) {ordinary : Bool} {limit : Loan.Bound}
    {ds : List Debit} (ok : x.verify ordinary limit ds = true)
    (e : Providers) (a : α) (s n extra : Nat) (room : i.size a + g (i.size a) ≤ n)
    (fallback : ordinary = true →
      let r := (p e).run sem a s
      Funded (i.phi a) (j.phi r.1) r.2.steps (.ofGate (limit.eval n + extra) 0)) :
    let r := (p e).run sem a s
    Funded (i.phi a) (j.phi r.1) r.2.steps (.ofGate (limit.eval n + extra) 0) ∧
      Debit.Paid ds (j.view r.1) (i.phi a) (j.phi r.1) r.2.steps := by
  unfold verify at ok
  split at ok
  · rename_i fast
    simp only [Bool.and_eq_true, List.isEmpty_iff] at fast
    exact ⟨fallback fast.1, by simp [fast.2, Debit.Paid]⟩
  split at ok <;> try contradiction
  rename_i rows left found
  obtain ⟨out,mem,seen,price⟩ := x.sound e a s n (i.view a) .unknown _ _ _ room trivial found
  obtain ⟨bill,refund⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok out mem)
  constructor
  · rcases Bool.or_eq_true_iff.mp bill with free | compare
    · exact fallback free
    obtain ⟨peak,net⟩ := Bool.and_eq_true_iff.mp compare
    have := Loan.Bound.fits_sound peak n
    have := Loan.Bound.fits_sound net n
    apply price.weaken
    simp only [StepBound.eval,Demand.Le,Demand.ofGate]
    omega
  · intro d declared yes
    have bound := Debit.check_sound (List.all_eq_true.mp refund d declared) seen yes n
    have debit := price.2
    simp only [StepBound.eval] at debit
    omega

end Lorenz.Static.StepAnalysis
