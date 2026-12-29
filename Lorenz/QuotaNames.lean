import Lorenz.GrantLimit
import Lorenz.QuotaBounds

/-!
# Which resources can a program mention in its trace?

A balance of zero does not imply that no owner exists. Count owners at
each boundary to show that even a zero-sized transfer needs a declared
name, including when the implementation was supplied separately in Lean.
-/
namespace Lorenz.Store.Ledger

/-- No input owner of this name means no corresponding output owner and
no movement of this name anywhere inside the call. -/
def Local (tag : String) (before after : Nat) (log : List Event) : Prop :=
  before = 0 → after = 0 ∧ ∀ m, Event.quota tag m ∉ log

variable {tag : String} {a b c : Nat} {xs ys : List Event}

theorem Local.nil (a : Nat) : Local tag a a [] := by simp [Local]

theorem Local.seq (h : Local tag a b xs) (k : Local tag b c ys) :
    Local tag a c (xs ++ ys) := by
  intro none
  obtain ⟨zero,left⟩ := h none
  obtain ⟨done,right⟩ := k zero
  exact ⟨done, fun m => by simp [left m,right m]⟩

theorem Local.frame (h : Local tag a b xs) (c : Nat) :
    Local tag (a+c) (b+c) xs := by
  intro none
  obtain ⟨zero,excluded⟩ := h (by omega)
  exact ⟨by omega,excluded⟩

end Lorenz.Store.Ledger

namespace Lorenz.Static
open Store Ledger

variable {α β : Type} {i : Account α} {j : Account β}

private theorem primitive_local (op : Op α β) (a : α) (s : Nat) (tag : String)
    (inside : (Prog.prim op).allowed .pool = true) :
    Local tag ((inputSize op).owners a tag) ((outputSize op).owners (sem op a s).1 tag)
      ((Prog.prim op).history sem observe a s) := by
  cases op
  case grant | settle => contradiction
  case edit e =>
    have same := congrArg (fun t => t.owners tag) (e.same a)
    simp only [Account.totals] at same
    change Local tag _ (Kind.measure _ |>.owners (e.apply a) tag) []
    rw [same]
    exact .nil _
  case splitQuota t =>
    simp only [Prog.history,observe,sem,Quota.split]
    by_cases eq : t = tag <;> split <;>
      simp [Local,eq,Ne.symm, inputSize,outputSize,pair,wordSize,quotaSize,sum]
  case spend t | mergeQuota t =>
    by_cases eq : t = tag <;>
      simp [Local,eq,Ne.symm,inputSize,outputSize,pair,unitSize,quotaSize,Prog.history,observe,sem]
  case request | reserve =>
    simp only [Prog.history,observe,sem,Buffer.reserve]
    split <;> (try split) <;>
      simp [Local,inputSize,outputSize,pair,sum,bufferSize,wordSize,pendingSize]
  case testLen =>
    simp only [sem]
    split <;> exact .nil _
  all_goals
    simp [Local,inputSize,outputSize,pair,bufferSize,wordSize,pendingSize,
      unitSize,savedSize,free,sem,Prog.history,observe]

theorem Shape.locality {p : Prog Op α β} (h : Shape i j p) (inside : p.allowed .pool = true)
    (a : α) (s : Nat) (tag : String) :
    Local tag (i.owners a tag) (j.owners (p.run sem a s).1 tag) (p.history sem observe a s) := by
  induction h generalizing s with
  | skip | tick | unit | ununit | inl | inr => exact .nil _
  | swap =>
    simp only [Prog.run,pair,Nat.add_comm]
    exact .nil _
  | assoc =>
    simp only [Prog.run,pair,Nat.add_assoc]
    exact .nil _
  | dist =>
    obtain ⟨x,y⟩ := a
    cases x <;> exact .nil _
  | prim op => exact primitive_local op a s tag inside
  | seq _ _ ih ik =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp inside
    exact (ih l _ _).seq (ik r _ _)
  | first _ ih => exact (ih inside a.1 s).frame _
  | branch _ _ ih ik =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp inside
    cases a with
    | inl x => exact ih l x s
    | inr x => exact ik r x s
  | @loop _ body n _ _ ih =>
    simp only [Prog.run,Prog.history,Prog.allowed] at inside ⊢
    induction n generalizing a s with
    | zero => exact .nil _
    | succ n hk =>
      rw [Prog.iter, Prog.historyLoop]
      exact (ih inside _ _).seq (hk _ _)
  | call _ ih => exact ih inside a s

end Lorenz.Static

namespace Lorenz.Named
open Static Store Ledger

theorem Signature.Implementation.locality {b : Signature} (f : b.Implementation)
    (x : b.Input) (s : Nat) (tag : String)
    (none : (layout b.params).measure.owners x tag = 0) :
    (layout b.results).measure.owners (f.code.run sem x s).1 tag = 0 ∧
      ∀ m, Event.quota tag m ∉ f.code.history sem observe x s :=
  f.shaped.locality (Prog.allowed_of_internal f.internal .pool) x s tag none

namespace Grant

theorem history (gs : List Grant) (env : Providers) (s : Nat) :
    ((supply gs).link env).history sem observe () s =
      gs.map fun g => Event.quota g.tag (.grant g.amount) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [supply, Block.seq, Block.unit, Block.prim, Block.first, Block.second, Block.swap,
      Block.leaf, Prog.history, List.nil_append, List.append_nil, observe, Option.toList_some,
      List.cons_append, Prog.run, List.map_cons]
    exact congrArg (Event.quota g.tag (.grant g.amount) :: ·) (ih _)

theorem unlisted {gs : List Grant} {tag : String} (absent : tag ∉ gs.map Grant.tag)
    (x : Value (fields gs)) :
    (layout (fields gs)).measure.owners x tag = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    change (if g.tag = tag then 1 else 0) + _ = 0
    rw [ite_eq_right (Ne.symm absent.1), Nat.zero_add]
    exact ih absent.2 x.2

theorem recover_unlisted {gs : List Grant} {tag : String} (absent : tag ∉ gs.map Grant.tag)
    (env : Providers) (x : Value (fields gs)) (s : Nat) (m : Movement) :
    Event.quota tag m ∉ ((recover gs).link env).history sem observe x s := by
  induction gs generalizing s with
  | nil => exact List.not_mem_nil
  | cons g gs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    obtain ⟨q,x⟩ := x
    simp [recover, Block.seq, Block.ununit, Block.prim, Block.first, Block.swap,
      Block.leaf, Prog.history, observe, Prog.run, absent.1]
    exact ih absent.2 x _

end Grant

/-- All events for an undeclared name are impossible, including a
zero-sized split, payment or return. -/
theorem Enclosed.unlisted (p : Enclosed) (env : Providers) (s : Nat) {tag : String}
    (absent : tag ∉ p.grants.map Grant.tag) (m : Movement) :
    Event.quota tag m ∉ (p.program.link env).history sem observe () s := by
  have inside (x : Value (Grant.fields p.grants)) (t : Nat) :=
    ((p.body.shaped env).locality ((p.body.allowed_ok env .pool).trans p.internal)
      x t tag (Grant.unlisted absent x)).2 m
  obtain ⟨_ | ⟨g,gs⟩,body,ok⟩ := p
  · exact inside () s
  · have first := Grant.history (g :: gs) env s
    have last (x t) := Grant.recover_unlisted absent env x t m
    simp only [program, Block.seq, Prog.history, List.mem_append, not_or]
    refine ⟨?_,inside _ _,last _ _⟩
    erw [first]
    intro mem
    obtain ⟨h,hg,eq⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨h,hg,(Event.quota.inj eq).1⟩)

theorem Enclosed.granted (p : Enclosed) (env : Providers) (s : Nat) {g : Grant}
    (listed : g ∈ p.grants) :
    Event.quota g.tag (.grant g.amount) ∈ (p.program.link env).history sem observe () s := by
  obtain ⟨_ | ⟨h,gs⟩,body,ok⟩ := p
  · exact (List.not_mem_nil listed).elim
  · simp only [program, Block.seq, Prog.history, List.mem_append]
    left
    erw [Grant.history (h :: gs) env s]
    exact List.mem_map.mpr ⟨g,listed,rfl⟩

/-- The observation used by the checker contains exactly the declared
names, with a precise total even when the grant is zero. -/
theorem Enclosed.report_lookup (p : Enclosed) (env : Providers) (s : Nat) (tag : String) :
    let log := (p.program.link env).history sem observe () s
    (report log).lookup tag =
      if tag ∈ p.grants.map Grant.tag then some (total spend tag log) else none := by
  intro log
  split
  · rename_i declared
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp declared
    have visible : (report log).lookup g.tag ≠ none := by
      intro missing
      apply (report_none _ _).mp missing
      exact List.mem_map.mpr ⟨(g.tag,0), List.mem_filterMap.mpr
        ⟨_,p.granted env s mem,rfl⟩,rfl⟩
    have total := report_total g.tag log
    cases h : (report log).lookup g.tag with
    | none => contradiction
    | some n => exact congrArg some (by simpa [h] using total)
  · rename_i absent
    apply (report_none _ _).mpr
    rintro listed
    obtain ⟨⟨t,n⟩,mem,rfl⟩ := List.mem_map.mp listed
    obtain ⟨e,logged,charge⟩ := List.mem_filterMap.mp mem
    cases e
    case quota k move =>
      have miss := p.unlisted env s absent move
      cases move <;> simp [Event.charge?] at charge
      all_goals obtain ⟨rfl,_⟩ := charge; exact miss logged
    all_goals contradiction

namespace Parsed

variable {root other : Modules.Project} (p : Parsed root) (q : Parsed other)

/-- Comparing programs ignores the order of grants and the subdivision of
payments. It observes every release, the public results, grant names and
the total spent under each name. -/
def SameDelivery (s : Nat) : Prop :=
  (drops p.block.code s).map Buffer.data = (drops q.block.code s).map Buffer.data ∧
  (publications p.block.code s).map Buffer.data = (publications q.block.code s).map Buffer.data ∧
    ∀ tag, (tag ∈ p.pool.grants.map Grant.tag ↔ tag ∈ q.pool.grants.map Grant.tag) ∧
      total spend tag (events p.block.code s) = total spend tag (events q.block.code s)

private theorem observed (s : Nat) (tag : String) :
    (report (events p.block.code s)).lookup tag =
      if tag ∈ p.pool.grants.map Grant.tag then some (total spend tag (events p.block.code s))
      else none := by
  rw [events_eq,← p.block.original]
  exact p.pool.report_lookup .original s tag

theorem delivery_iff (s : Nat) :
    Profile.delivery p.block.code s = Profile.delivery q.block.code s ↔ p.SameDelivery q s := by
  simp only [SameDelivery, Profile.delivery, spending, Prod.mk.injEq,report_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun tag => ?_
  constructor
  · intro equal
    constructor
    · rw [p.observed, q.observed] at equal
      split at equal <;> split at equal <;> first
        | contradiction
        | exact iff_of_true (by assumption) (by assumption)
        | exact iff_of_false (by assumption) (by assumption)
    · rw [← report_total, ← report_total, equal]
  · rintro ⟨names,paid⟩
    simp only [observed,names,paid]

/-- Given both completed profiles, a conflict is present exactly when
some covered size distinguishes the two programs. -/
theorem compare_iff (s : Nat) (a : p.Table s) (b : q.Table s) :
    Profile.conflicts a.val b.val = [] ↔ ∀ n ≥ s, p.SameDelivery q n := by
  constructor
  · exact fun ok n le => (p.delivery_iff q n).mp (p.compare_delivery q s a b ok n le)
  · intro all
    cases eq : Profile.conflicts a.val b.val with
    | nil => rfl
    | cons pair rest =>
      obtain ⟨x,y⟩ := pair
      have mem : (x,y) ∈ Profile.conflicts a.val b.val := eq ▸ List.mem_cons_self
      obtain ⟨le,left,right,ne⟩ := Profile.changed_delivery a.property b.property mem
      have yes := (p.delivery_iff q _).mpr (all _ le)
      exact (ne (left.symm.trans (yes.trans right))).elim

end Parsed

/-- An explicit caller allowance governs the name of every transfer,
even when all numerical totals for that name are zero. -/
theorem Parsed.authorized {root : Modules.Project} (p : Parsed root) {limits : Spending}
    (ok : Grant.checkLimits p.pool.grants limits = .ok ()) (env : Providers) (s : Nat)
    {tag : String} {m : Movement}
    (logged : Event.quota tag m ∈ (p.block.link env).history sem observe () s) :
    ∃ cap, limits.lookup tag = some cap ∧ Grant.amountFor tag p.pool.grants ≤ cap := by
  have listed : tag ∈ p.pool.grants.map Grant.tag := by
    by_cases present : tag ∈ p.pool.grants.map Grant.tag
    · exact present
    · exact (p.pool.unlisted env s present m logged).elim
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp listed
  exact Grant.permitted ok mem

/-- Portable admission plus spending bounds implies the same goal used by
the linked checker, for every provider and every larger storage size. -/
theorem Parsed.goalAt {root : Modules.Project} (p : Parsed root) (funded : Bool) (b : Budget)
    (budget : p.block.portableCheck b = true) {costs : SpendingGoals}
    (paid : coversSpending (p.pool.rangesAt funded) costs = true) (env : Providers)
    (s : Nat) (more : b.cells ≤ s) :
    Verify.Holds (p.block.link env) ⟨b.steps,b.frames,.any,costs⟩ s := by
  have fits : p.block.portableQuote.Fits b := of_decide_eq_true budget
  have room : p.block.portableQuote.Fits { b with cells := s } :=
    ⟨fits.1,Nat.le_trans fits.2.1 more,fits.2.2⟩
  refine ⟨p.portable_sound _ (decide_eq_true room) env,?_⟩
  simp only [Verify.Goal.accepts, Verify.Observation.accepts, Bool.and_true, List.all_eq_true]
  rintro ⟨tag,r⟩ mem
  obtain ⟨_,present,covers⟩ := coversSpending.entry paid mem
  have declared : tag ∈ p.pool.grants.map Grant.tag := by
    unfold Enclosed.rangesAt at present
    split at present
    · contradiction
    obtain ⟨g,h,eq⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨g,h,(Prod.mk.inj eq).1⟩
  apply SpendRange.accepts_iff.mpr
  rw [spending,events_eq]
  have lookup := p.pool.report_lookup env s tag
  simp only [declared,ite_true] at lookup
  exact ⟨_,lookup,SpendRange.contains_of_covers covers
    (p.pool.range_soundAt funded present env s (fun _ => p.block.portableClear env s room.2.1))⟩

theorem Parsed.portable_goal {root : Modules.Project} (p : Parsed root) (b : Budget)
    (budget : p.block.portableCheck b = true) {costs : SpendingGoals}
    (paid : coversSpending p.pool.ranges costs = true) (env : Providers)
    (s : Nat) (more : b.cells ≤ s) :
    Verify.Holds (p.block.link env) ⟨b.steps,b.frames,.any,costs⟩ s :=
  p.goalAt false b budget paid env s more

end Lorenz.Named
