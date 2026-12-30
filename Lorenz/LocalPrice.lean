import Lorenz.Pricing

/-!
# Combining direct and amortized estimates locally

A direct price bounds the actual demand. An amortized price can also spend
input potential and accounts for potential retained on output. A local
comparison first restores a bound on the input potential. Only then can
we combine the smaller direct bounds.

Advance size and proved owner facts in program order. Ordinary calls may
use the selected body. Portable calls use only the declared observations
and bill. Unknown argument lengths fall back to the enclosing size.
-/
namespace Lorenz

def Usage.meet (x y : Usage) : Usage :=
  ⟨x.steps.meet y.steps, x.cells.meet y.cells, x.frames.meet y.frames⟩

theorem Usage.le_meet {u x y : Usage} (h : u.Le x) (k : u.Le y) : u.Le (x.meet y) := by
  simp only [Usage.Le, Usage.meet, Demand.Le, Demand.meet] at *
  omega

namespace Static
open Store

/-- Bound the amount of linked code inspected by local pricing. -/
def linkedWeightLimit := 65536

namespace LocalPrice
open Fact

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}
  {p : Providers → Prog Op α β} {q : Providers → Prog Op β γ}

/-- Apply an already proved transfer to all the incoming alternatives,
sharing the ordinary flow budget. Losing an observation is safe. -/
def advance (f : Analysis) (weight : Nat) (ms : List Mark) : List Mark :=
  if weight ≤ Analysis.allowance then Analysis.across f weight Analysis.allowance ms else [.unknown]

theorem advance_ok {root x y : Tree} {ms : List Mark} {f : Analysis} {w : Nat}
    (ok : ∀ n, Fact.Describes (f n) x y) (h : Described root ms x) :
    Described root (advance f w ms) y := by
  obtain ⟨m,mem,h⟩ := h
  unfold advance
  split
  · exact Analysis.across_sound ok w Analysis.allowance mem h
  · exact ⟨.unknown,List.mem_singleton_self _,trivial⟩

/-- Restoring the input potential makes an amortized estimate a
direct one. Cell accounting also includes the initialized length. -/
private def restore (n : Nat) (u : Usage) : Usage :=
  ⟨⟨n + u.steps.peak, (n : Int) + u.steps.net⟩,
   ⟨2*n + u.cells.peak, (↑(2*n) : Int) + u.cells.net⟩, u.frames⟩

private theorem better {a : α} {r : β × Usage} {d c : Usage} {n : Nat}
    (size : i.size a ≤ n) (direct : r.2.Le d) (am : Covered i j a r c) :
    r.2.Le (d.meet (restore n c)) := by
  apply Usage.le_meet direct
  have := i.bounded a
  simp only [Covered,Funded] at am
  simp only [Usage.Le,Demand.Le,restore]
  exact ⟨by omega,by omega,am.2.2⟩

private def allowance (x : Block i j) : PriceMode → Allowance
  | .linked => ⟨x.growth,x.plan,.zero⟩
  | .portable => x.portable

private theorem priced (x : Block i j) (mode : PriceMode) (env : Providers) :
    PriceBound i j (x.link (mode.target env)) (allowance x mode) := by
  cases mode with
  | linked =>
    simp only [PriceMode.target,allowance,x.original,x.correctGrowth,x.correctOffer]
    exact .ofShape x.shape
  | portable => exact x.priced env

def leaf (p : Prog Op α β) (shape : Shape i j p) (f : Flow)
    (ok : ∀ a s, Fact.Describes f (i.view a) (j.view (p.run sem a s).1)) :
    LocalPrice i j (fun _ => p) where
  cost _ n ms :=
    let upper := n + (infer p).growth
    let am := p.quote (price upper)
    ⟨((infer p).cost n).meet (restore n am),am,upper,advance (.single f) 1 ms⟩
  sound _ _ a s n _ _ size h := by
    obtain ⟨grow,direct⟩ := shape.sound a s n size
    have am := shape.covered a s (n + (infer p).growth) (by omega)
    exact ⟨better size direct am,am,by dsimp; omega,
      advance_ok (w := 1) (Fact.Describes.single (ok a s)) h⟩

def seq (x : LocalPrice i j p) (y : LocalPrice j k q) :
    LocalPrice i k (fun e => .seq (p e) (q e)) where
  cost mode n ms :=
    let l := x.cost mode n ms
    let r := y.cost mode l.next l.marks
    let am := l.amortized.seq r.amortized
    ⟨(l.direct.seq r.direct).meet (restore n am),am,r.next,r.marks⟩
  sound mode env a s n root ms size h := by
    obtain ⟨ld,la,ln,lm⟩ := x.sound mode env a s n root ms size h
    obtain ⟨rd,ra,rn,rm⟩ := y.sound mode env ((p (mode.target env)).run sem a s).1
      (((p (mode.target env)).run sem a s).2.cells.remaining s) _ _ _ ln lm
    exact ⟨better size (Usage.seq_mono ld rd) (la.seq ra),la.seq ra,rn,rm⟩

def first (x : Block i j) :
    LocalPrice (pair i k) (pair j k) (fun e => .first (x.link e)) where
  cost mode n ms :=
    let l := x.localPrice.cost mode n (ms.map Mark.fst)
    let right := (Mark.shared ms true).snd
    ⟨l.direct,l.amortized,n + (allowance x mode).growAt n,l.marks.map fun m => .pair m right⟩
  sound mode env a s n root ms size h := by
    obtain ⟨m,mem,hm⟩ := h
    simp only [pair] at hm size
    obtain ⟨d,c,_,v,mv,hv⟩ := x.localPrice.sound mode env a.1 s n root (ms.map Mark.fst)
      (by omega) ⟨m.fst,List.mem_map.mpr ⟨_,mem,rfl⟩,hm.fst⟩
    have small := (allowance x mode).grow_mono (show i.size a.1 ≤ n by omega)
    have g := ((priced x mode env).paid a.1 s (n + (allowance x mode).growAt n) (by omega)).1.1
    refine ⟨d,c.first k a.2,?_,.pair v (Mark.shared ms true).snd,
      List.mem_map.mpr ⟨v,mv,rfl⟩,hv,(Mark.shared_ok mem hm).snd⟩
    simp only [Prog.run,pair]
    omega

private def arm (left : Bool) (ms : List Mark) : List Mark :=
  ms.filterMap fun m => match m with
    | .inl u => if left then some u else none
    | .inr u => if left then none else some u
    | _ => some .unknown

private theorem arm_ok {left : Bool} {root x : Tree} {ms : List Mark}
    (h : Described root ms (if left then .inl x else .inr x)) :
    Described root (arm left ms) x := by
  obtain ⟨m,mem,hm⟩ := h
  unfold arm
  cases left <;> cases m <;> simp only [Bool.false_eq_true,ite_false,ite_true,Holds] at hm <;>
    try contradiction
  all_goals first
    | exact ⟨.unknown,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,trivial⟩
    | exact ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,hm⟩

/-- Price both arms, but an impossible input contributes no exit. -/
private def exits (before after : List Mark) : List Mark :=
  if before.isEmpty then [] else after

private theorem mem_exits {root x : Tree} {ms post : List Mark} {m : Mark}
    (h : Described root ms x) (mem : m ∈ post) : m ∈ exits ms post := by
  obtain ⟨v,mv,_⟩ := h
  cases ms <;> simp_all [exits]

def branch {p : Providers → Prog Op α γ} (x : LocalPrice i k p) (y : LocalPrice j k q) :
    LocalPrice (sum i j) k (fun e => .branch (p e) (q e)) where
  cost mode n ms :=
    let left := arm true ms
    let right := arm false ms
    let l := x.cost mode n left
    let r := y.cost mode n right
    ⟨l.direct.join r.direct,l.amortized.join r.amortized,max l.next r.next,
      cap (exits left l.marks ++ exits right r.marks)⟩
  sound mode env a s n root ms size h := by
    cases a with
    | inl a =>
      have input := arm_ok (left := true) (x := i.view a) h
      obtain ⟨d,c,g,v,mv,hv⟩ := x.sound mode env a s n root _ size input
      exact ⟨d.trans (Usage.le_join_left ..),c.weaken (Usage.le_join_left ..),
        Nat.le_trans g (Nat.le_max_left ..),mem_cap (List.mem_append_left _ (mem_exits input mv)) hv⟩
    | inr b =>
      have input := arm_ok (left := false) (x := j.view b) h
      obtain ⟨d,c,g,v,mv,hv⟩ := y.sound mode env b s n root _ size input
      exact ⟨d.trans (Usage.le_join_right ..),c.weaken (Usage.le_join_right ..),
        Nat.le_trans g (Nat.le_max_right ..),mem_cap (List.mem_append_right _ (mem_exits input mv)) hv⟩

def call (x : LocalPrice i j p) : LocalPrice i j (fun e => .call (p e)) where
  cost mode n ms :=
    let l := x.cost mode n ms
    ⟨l.direct.invoke,l.amortized.invoke,l.next,l.marks⟩
  sound mode env a s n root ms size h := by
    obtain ⟨d,c,g,m⟩ := x.sound mode env a s n root ms size h
    exact ⟨Usage.invoke_mono d,c.invoke,g,m⟩

/-- Propose facts common to the first and second entries. Check the
proposal against every successor before pricing the body under it. -/
private def stable (f : Flow) (ms : List Mark) : Mark :=
  let start := Mark.shared ms true
  let m := Mark.shared (start :: f start)
  if (f m).all (·.entails m) then m else .unknown

private theorem stable_start {root x : Tree} {ms : List Mark} (f : Flow)
    (h : Described root ms x) : Holds root (stable f ms) x := by
  obtain ⟨m,mem,h⟩ := h
  simp only [stable]
  split
  · exact Mark.shared_ok List.mem_cons_self (Mark.shared_ok mem h)
  · trivial

private theorem stable_step {root x y : Tree} {ms : List Mark} {f : Flow}
    (ok : Fact.Describes f x y) (h : Holds root (stable f ms) x) :
    Holds root (stable f ms) y := by
  simp only [stable] at *
  split
  · rename_i yes
    rw [ite_eq_left yes] at h
    obtain ⟨m,mem,hm⟩ := ok _ _ h
    exact hm.of_entails (List.all_eq_true.mp yes _ mem)
  · trivial

/-- Enclose the current entries and all their immediate successors.
A fixed point ends the analysis early, including for long counts. -/
private def extend (f : Flow) (m : Mark) : Mark :=
  .common true m (Mark.shared (f m) true)

private def entries (f : Flow) : Nat → Mark → Mark
  | 0,m => m
  | k+1,m =>
    let next := extend f m
    if next = m then m else entries f k next

private theorem entries_step (f : Flow) (m : Mark) (k : Nat) :
    entries f (k+1) m = entries f k (extend f m) := by
  simp only [entries]
  split
  · rename_i eq
    cases k <;> simp [entries,eq]
  · rfl

private theorem entries_ok (x : Block i i) (env : Providers) (fuel : Nat) {root : Tree}
    (k t : Nat) (le : t ≤ k) (a : α) (s : Nat) {m : Mark} (h : Holds root m (i.view a)) :
    Holds root (entries (x.summarize fuel) k m)
      (i.view (Prog.iter ((x.link env).run sem) t a s).1) := by
  induction k generalizing t m a s with
  | zero =>
    have : t = 0 := by omega
    subst t
    exact h
  | succ k ih =>
    rw [entries_step]
    cases t with
    | zero => exact ih 0 (Nat.zero_le _) a s (Mark.common_ok (.inl h))
    | succ t =>
      obtain ⟨o,mem,valid⟩ := x.covers env fuel a s root m h
      let r := (x.link env).run sem a s
      exact ih t (by omega) r.1 (r.2.cells.remaining s)
        (Mark.common_ok (.inr (Mark.shared_ok mem valid)))

/-- Spend at most the transfer budget. When a full pass over all
entries is too large, try a checked invariant instead. -/
private def entryMark (x : Block i i) (visits : Nat) (ms : List Mark) : Mark :=
  if visits * max 1 x.flowWeight ≤ Analysis.allowance then
    entries (x.summarize (Analysis.allowance / visits)) (visits-1) (Mark.shared ms true)
  else stable (x.summarize (Analysis.allowance/2)) ms

private theorem entryMark_ok (x : Block i i) (env : Providers) (visits : Nat)
    (a : α) (s : Nat) {root : Tree} {ms : List Mark} (h : Described root ms (i.view a))
    (t : Nat) (lt : t < visits) :
    Holds root (entryMark x visits ms) (i.view (Prog.iter ((x.link env).run sem) t a s).1) := by
  unfold entryMark
  split
  · obtain ⟨m,mem,h⟩ := h
    exact entries_ok x env _ _ t (by omega) a s (Mark.shared_ok mem h)
  · have init := stable_start (x.summarize (Analysis.allowance/2)) h
    clear h
    induction t generalizing a s with
    | zero => exact init
    | succ t ih =>
      let r := (x.link env).run sem a s
      exact ih r.1 (r.2.cells.remaining s) (by omega)
        (stable_step (x.covers env _ a s) init)

/-- A visit starts at the largest reachable size, under observations
valid on every visit. A separate loop transfer supplies exit facts. -/
def loop (x : Block i i) (visits : Nat) :
    LocalPrice i i (fun e => .loop visits (x.link e)) where
  cost mode n ms :=
    let u := allowance x mode
    let entry := entryMark x visits ms
    let step := x.localPrice.cost mode (n + (u.times (visits-1)).growAt n) [entry]
    let flow := Analysis.loop visits x.flowWeight x.summarize
    let am := step.amortized.times visits
    ⟨(step.direct.times visits).meet (restore n am),am,n + (u.times visits).growAt n,
      advance flow (1 + visits * x.flowWeight) ms⟩
  sound mode env a s n root ms size h := by
    let u := allowance x mode
    have paid : PriceBound i i (x.link (mode.target env)) u := priced x mode env
    let upper := n + (u.times (visits-1)).growAt n
    let entry := entryMark x visits ms
    let step := x.localPrice.cost mode upper [entry]
    have repeatBound (k : Nat) (b : α) (room : k ≠ 0 →
        i.size b + (u.times (k-1)).growAt (i.size b) ≤ upper)
        (t : Nat) (inv : ∀ j, j < k → Holds root entry
          (i.view (Prog.iter ((x.link (mode.target env)).run sem) j b t).1)) :
        let r := Prog.iter ((x.link (mode.target env)).run sem) k b t
        r.2.Le (step.direct.times k) ∧ Covered i i b r (step.amortized.times k) := by
      induction k generalizing b t with
      | zero => exact ⟨.refl _,.refl ..,.refl ..,.refl _⟩
      | succ k ih =>
        have bound := room (Nat.succ_ne_zero k)
        rw [Nat.succ_sub_one] at bound
        obtain ⟨d,c,_⟩ := x.localPrice.sound mode env b t upper root [entry] (by omega)
          ⟨entry,List.mem_singleton_self _,inv 0 (Nat.zero_lt_succ k)⟩
        have g := (paid.paid b t _ (Nat.le_refl _)).1.1
        have next : k ≠ 0 → i.size ((x.link (mode.target env)).run sem b t).1 +
            (u.times (k-1)).growAt (i.size ((x.link (mode.target env)).run sem b t).1) ≤ upper := by
          intro positive
          have grow := u.grow_times (k-1) g
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at grow
          omega
        obtain ⟨d',c'⟩ := ih ((x.link (mode.target env)).run sem b t).1 next
          (((x.link (mode.target env)).run sem b t).2.cells.remaining t) (fun j lt => inv (j+1) (by omega))
        exact ⟨Usage.seq_mono d d',c.seq c'⟩
    obtain ⟨d,c⟩ := repeatBound visits a
        (fun _ => Nat.add_le_add size ((u.times _).grow_mono size)) s
        (entryMark_ok x (mode.target env) visits a s h)
    have g := ((paid.times visits).paid a s _ (Nat.le_refl _)).1.1
    exact ⟨better size d c,c,Nat.le_trans g (Nat.add_le_add size ((u.times visits).grow_mono size)),
      advance_ok (w := 1 + visits * x.flowWeight) (fun fuel => Analysis.loop_sound i.view ((x.link (mode.target env)).run sem)
        x.summarize (x.covers (mode.target env)) visits x.flowWeight fuel a s) h⟩

/-- A single leaf can use a constant ceiling proved by the owner
analysis. Unknown lengths always fall back to the enclosing size. -/
def limit (m : Mark) (n : Nat) : Nat := min n ((Transfer.ceiling m).getD n)

theorem limit_ok {m : Mark} {root : Tree} {k n : Nat}
    (h : Holds root m (.atom k)) (bound : k ≤ n) : k ≤ limit m n := by
  refine Nat.le_min.mpr ⟨bound,?_⟩
  cases eq : Transfer.ceiling m with
  | none => exact bound
  | some _ => exact Transfer.ceiling_ok h eq

/-- Reconstruct size from the current owner shape. A pending buffer
contributes both its old length and its full outstanding width. -/
def extent : Kind → Mark → Nat → Nat
  | .unit,_,_ | .word,_,_ | .writer,_,_ | .quota _,_,_ | .saved,_,_ => 0
  | .buffer,m,n => limit m.snd.size n
  | .pending,m,n => min n (limit m.snd.snd.size n + limit m.fst n)
  | .sealed _ k,m,n => extent k m n
  | .pair k l,m,n => min n (extent k m.fst n + extent l m.snd n)
  | .sum k l,m,n => match m with
    | .inl m => extent k m n
    | .inr m => extent l m n
    | _ => max (extent k .unknown n) (extent l .unknown n)

theorem extent_ok (k : Kind) (a : k.denote) {root : Tree} {m : Mark} {n : Nat}
    (h : Holds root m (k.measure.view a)) (size : k.measure.size a ≤ n) :
    k.measure.size a ≤ extent k m n := by
  induction k generalizing m with
  | unit | word | saved | writer | quota => exact Nat.le_refl _
  | buffer =>
    change Holds root m (.pair _ (.words _)) at h
    exact limit_ok h.snd.size size
  | pending =>
    change Holds root m (.pair (.atom a.width) (.pair _ (.words _))) at h
    change a.buf.data.length + a.width ≤ n at size
    exact Nat.le_min.mpr ⟨size,Nat.add_le_add (limit_ok h.snd.snd.size (by omega))
      (limit_ok h.fst (by omega))⟩
  | sealed _ _ ih => exact ih a h size
  | pair k l x y =>
    change Holds root m (.pair _ _) at h
    change k.measure.size a.1 + l.measure.size a.2 ≤ n at size
    exact Nat.le_min.mpr ⟨size,Nat.add_le_add (x a.1 h.fst (by omega)) (y a.2 h.snd (by omega))⟩
  | sum k l x y =>
    cases a with
    | inl a =>
      change Holds root m (.inl _) at h
      cases m <;> try contradiction
      · exact Nat.le_trans (x a (m := .unknown) trivial size) (Nat.le_max_left ..)
      · exact x a h size
    | inr a =>
      change Holds root m (.inr _) at h
      cases m <;> try contradiction
      · exact Nat.le_trans (y a (m := .unknown) trivial size) (Nat.le_max_right ..)
      · exact y a h size

/-- A typed cut can discard released owners even if fixed-size siblings
remain live. Potential is bounded by current logical size at both ends. -/
def cut {a b : Kind} {p : Providers → Prog Op a.denote b.denote}
    (x : LocalPrice a.measure b.measure p) : LocalPrice a.measure b.measure p where
  cost mode n ms :=
    let before := extent a (Mark.shared ms true) n
    let result := x.cost mode before ms
    let after := extent b (Mark.shared result.marks true) result.next
    { result with next := after, direct := result.direct.meet (LocalPrice.restore before result.amortized) }
  sound mode env v s n root ms size h := by
    have before := extent_ok a v (Mark.shared_ok (ranges := true) h.choose_spec.1 h.choose_spec.2) size
    obtain ⟨d,c,g,m⟩ := x.sound mode env v s _ root ms before h
    exact ⟨better before d c,c,
      extent_ok b _ (Mark.shared_ok m.choose_spec.1 m.choose_spec.2) g,m⟩

/-- A proved upper bound on a request word can reduce the quoted limit.
The executed code is unchanged. The cheaper quote must describe the same
result and usage for every free-cell allowance, including refusals. -/
def capped (cap : Nat) (word : α → Word) (width : Mark → Mark)
    (marked : ∀ a root m, Holds root m (i.view a) → Holds root (width m) (.atom (word a).toNat))
    (code : Nat → Prog Op α β) (quote : ∀ k, LocalPrice i j (fun _ => code k))
    (same : ∀ a s k, min (word a).toNat cap = min (word a).toNat k →
      (code cap).run sem a s = (code k).run sem a s) :
    LocalPrice i j (fun _ => code cap) where
  cost mode n ms := (quote (limit (width (Mark.shared ms true)) cap)).cost mode n ms
  sound mode env a s n root ms size h := by
    let m := width (Mark.shared ms true)
    have mark : Holds root m (.atom (word a).toNat) :=
      marked _ _ _ (Mark.shared_ok h.choose_spec.1 h.choose_spec.2)
    have cut : min (word a).toNat cap = min (word a).toNat (limit m cap) := by
      unfold limit
      cases eq : Transfer.ceiling m with
      | none => simp
      | some k =>
        have := Transfer.ceiling_ok mark eq
        simp only [Option.getD_some]
        omega
    rw [same a s _ cut]
    exact (quote (limit m cap)).sound mode env a s n root ms size h

private def request (cap : Nat) :
    LocalPrice (pair bufferSize wordSize) (sum pendingSize bufferSize)
      (fun _ => .prim (.request cap)) :=
  capped cap Prod.snd Mark.snd (fun _ _ _ h => h.snd) (fun k => .prim (.request k))
    (fun k => leaf _ (.prim (.request k)) _ (Transfer.primitive_ok (.request k)))
    (by rintro ⟨b,w⟩ s k eq; simp only [Prog.run, sem, eq])

/-- When the primitive operates on a buffer, its charge depends on the
focused owner. A complete destruction returns a zero-size unit. -/
def focus : {α β : Type} → (op : Op α β) →
    LocalPrice (inputSize op) (outputSize op) (fun _ => .prim op) →
    LocalPrice (inputSize op) (outputSize op) (fun _ => .prim op)
  | _,_,.drop,x | _,_,.publish,x => cut (a := .buffer) (b := .unit) x
  | _,_,.release,x => cut (a := .saved) (b := .unit) x
  | _,_,.settle t,x | _,_,.spend t,x => cut (a := .quota t) (b := .unit) x
  | _,_,.push _,x => cut (a := .buffer) (b := .buffer) x
  | _,_,.pushWord,x => cut (a := .pair .buffer .word) (b := .buffer) x
  | _,_,.reserve _,x => cut (a := .buffer) (b := .sum .pending .buffer) x
  | _,_,.request cap,_ => cut (a := .pair .buffer .word) (b := .sum .pending .buffer) (request cap)
  | _,_,_,x => x

/-- The argument price is admissible only after proving that it pays
for the concrete edit on every input described by the supplied marks. -/
def edit {a b : Kind} (e : Edit a b) (charge : Nat → Mark → Nat)
    (ok : ∀ x n root m, a.measure.size x ≤ n → Holds root m (a.measure.view x) →
      e.actual x ≤ charge n m) :
    LocalPrice a.measure b.measure (fun _ => .prim (.edit e)) where
  cost _ n ms :=
    let u := Usage.tick (charge n (Mark.shared ms true))
    ⟨u,u,n,advance (.single e.flow) 1 ms⟩
  sound _ _ x _ n root ms size h := by
    have work := Usage.tick_mono (ok x n root _ size
      (Mark.shared_ok (ranges := true) h.choose_spec.1 h.choose_spec.2))
    have len := congrArg Account.Totals.size (e.same x)
    have pot := congrArg Account.Totals.phi (e.same x)
    simp only [Account.totals] at len pot
    refine ⟨work,?_,len ▸ size,advance_ok (w := 1) (Fact.Describes.single (e.describes x)) h⟩
    apply Covered.weaken _ work
    simp only [Prog.run,sem,Covered,len,pot]
    exact ⟨.refl ..,.refl ..,.refl _⟩

end LocalPrice
end Static
end Lorenz
