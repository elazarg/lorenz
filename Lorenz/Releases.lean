import Lorenz.Interface
import Lorenz.Stable
import Lorenz.Iteration

/-!
# Following observable releases through a client

Pair the usual abstract state with a stack of arrays in release order,
newest first. This second component exists only in the proof and the
optional analysis. In the audit channel a call forgets the stack because
its implementation may drop private buffers. Only the enclosing pool can
publish, so a call preserves the complete stack of published buffers.

The default analysis covers every history. The funded analysis may
discard the refusal arm of reserve and request because its caller must
prove that the history contains no allocator refusals. Other choices
and the public summaries of opaque calls stay unchanged.
-/
namespace Lorenz.Static
open Store Fact

namespace Releases

/-- The concrete stack is unbounded. The analysis can forget any tail. -/
def record (ch : Channel) (t : Tree) (es : List Event) : Tree :=
  (es.filterMap ch.buffer?).foldl (fun tail b => .pair (.words b.data) tail) t

@[simp] theorem record_append (ch : Channel) (t : Tree) (xs ys : List Event) :
    record ch t (xs ++ ys) = record ch (record ch t xs) ys := by
  simp [record,List.filterMap_append]

end Releases

/-- The same transfer must work with any initial history, any initial
storage and any conforming binding of the calls. -/
structure Releases {α β : Type} (i : Account α) (j : Account β)
    (link : Providers → Prog Op α β) where
  analyze : Bool → Channel → Analysis
  sound_if : ∀ funded ch env fuel a s t, (funded = true → Clear ((link env).history sem observe a s)) →
    Describes (analyze funded ch fuel) (.pair (i.view a) t)
      (.pair (j.view ((link env).run sem a s).1)
        (Releases.record ch t ((link env).history sem observe a s)))

namespace Releases

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

def analysis {link : Providers → Prog Op α β} (x : Releases i j link) : Channel → Analysis :=
  x.analyze false

theorem sound {link : Providers → Prog Op α β} (x : Releases i j link)
    (ch : Channel) (env : Providers) (fuel : Nat) (a : α) (s : Nat) (t : Tree) :
    Describes (x.analysis ch fuel) (.pair (i.view a) t)
      (.pair (j.view ((link env).run sem a s).1)
        (record ch t ((link env).history sem observe a s))) :=
  x.sound_if false ch env fuel a s t (by intro h; contradiction)

/-- Closed pieces can preserve the stack of a channel even when they
release buffers on the other channel. -/
private def quiet (ch : Channel) : {α β : Type} → Prog Op α β → Bool
  | _, _, .prim .publish => false
  | _, _, .prim .drop => match ch with | .audit => false | .published => true
  | _, _, .seq x y | _, _, .branch x y => quiet ch x && quiet ch y
  | _, _, .loop _ x | _, _, .first x | _, _, .call x => quiet ch x
  | _, _, _ => true

private theorem internal_quiet (p : Prog Op α β) (inside : p.internal = true) :
    quiet .published p = true := by
  induction p with
  | prim op => cases op <;> first | rfl | contradiction
  | seq x y hx hy | branch x y hx hy =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp inside
    exact Bool.and_eq_true_iff.mpr ⟨hx l,hy r⟩
  | loop _ _ h | first _ h | call _ h => exact h inside
  | _ => rfl

private theorem quiet_ok (ch : Channel) (p : Prog Op α β) (ok : quiet ch p = true)
    (a : α) (s : Nat) (t : Tree) :
    record ch t (p.history sem observe a s) = t := by
  induction p generalizing s t with
  | prim op =>
    cases op <;> try (cases ch <;> rfl)
    case publish => contradiction
    case drop => cases ch <;> first | rfl | contradiction
    all_goals
      simp only [record,Prog.history,observe,Option.toList_some]
    case request limit => cases (sem (.request limit) a s).1 <;> cases ch <;> rfl
    case reserve width => cases (sem (.reserve width) a s).1 <;> cases ch <;> rfl
  | seq x y hx hy =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    rw [Prog.history,record_append,hx l,hy r]
  | first p h => exact h ok a.1 s t
  | branch x y hx hy =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | inl a => exact hx l a s t
    | inr b => exact hy r b s t
  | loop n p h =>
    have yes : quiet ch p = true := ok
    clear ok
    rw [Prog.history]
    induction n generalizing a s t with
    | zero => rfl
    | succ n ih => rw [Prog.historyLoop,record_append,h yes,ih]
  | call p h => exact h ok a s t
  | _ => rfl

/-- Recover an exact empty sequence after allocation, rollback or a loop
which forgot the original words. Keep this refinement local to the optional
analysis. Growing literal lists can obstruct a numerical loop invariant. -/
private def recover : Mark → Mark
  | .words m src =>
    .words m (if Transfer.ceiling m = some 0 then some ⟨.copies [],[]⟩ else src)
  | .pair a b => .pair (recover a) (recover b)
  | .inl a => .inl (recover a)
  | .inr a => .inr (recover a)
  | m => m

private theorem recover_ok {root t : Tree} {m : Mark} (h : Holds root m t) :
    Holds root (recover m) t := by
  induction m generalizing t with
  | words n src =>
    cases t <;> try contradiction
    case words xs =>
      rw [recover]
      refine ⟨h.1,?_⟩
      split
      · rename_i eq
        have empty := Transfer.ceiling_ok h.1 eq
        have same : xs = [] := by simpa using empty
        subst xs
        intro seq track
        cases track
        exact ⟨[],⟨by simp [fitsWords],0,rfl⟩,rfl,by simp [fitsWords]⟩
      · exact h.2
  | pair a b ha hb =>
    cases t <;> try contradiction
    exact ⟨ha h.1,hb h.2⟩
  | inl a ha | inr a ha =>
    cases t <;> try contradiction
    exact ha h
  | _ => exact h

private def transferIf {link : Providers → Prog Op α β} (f : Bool → Flow)
    (ok : ∀ funded env a s, (funded = true → Clear ((link env).history sem observe a s)) →
      Describes (f funded) (i.view a) (j.view ((link env).run sem a s).1))
    (keep : Channel → Bool)
    (same : ∀ ch, keep ch = true → ∀ env a s t,
      record ch t ((link env).history sem observe a s) = t) :
    Releases i j link where
  analyze funded ch := Analysis.single fun m =>
    (f funded (recover m.fst)).map fun y => .pair y (if keep ch then m.snd else .unknown)
  sound_if funded ch env fuel a s t clear := by
    apply Describes.single
    intro root m h
    obtain ⟨y,mem,hv⟩ := ok funded env a s clear root _ (recover_ok h.fst)
    refine ⟨_, List.mem_map.mpr ⟨y,mem,rfl⟩, hv, ?_⟩
    split
    · rename_i yes
      rw [same ch yes]
      exact h.snd
    · trivial

def transfer {link : Providers → Prog Op α β} (f : Flow)
    (ok : ∀ env a s, Describes f (i.view a) (j.view ((link env).run sem a s).1))
    (keep : Channel → Bool := fun _ => false)
    (same : ∀ ch, keep ch = true → ∀ env a s t,
      record ch t ((link env).history sem observe a s) = t := by intro ch h; contradiction) :
    Releases i j link :=
  transferIf (fun _ => f) (fun _ env a s _ => ok env a s) keep same

/-- A closed instruction sequence may have its own proof that a
particular outcome implies an allocator refusal. -/
def closedIf (p : Prog Op α β) (f : Bool → Flow)
    (ok : ∀ funded a s, (funded = true → Clear (p.history sem observe a s)) →
      Describes (f funded) (i.view a) (j.view (p.run sem a s).1)) :
    Releases i j (fun _ => p) :=
  transferIf f (fun funded _ => ok funded) (fun ch => quiet ch p) (fun ch same _ => quiet_ok ch p same)

def closed (p : Prog Op α β) (f : Flow)
    (ok : ∀ a s, Describes f (i.view a) (j.view (p.run sem a s).1)) :
    Releases i j (fun _ => p) :=
  closedIf p (fun _ => f) (fun _ a s _ => ok a s)

/-- Only the public postcondition describes a call's result. The independent
internality check proves that no provider can add to the published stack. -/
def provider {link : Providers → Prog Op α β} (f : Flow)
    (ok : ∀ env a s, Describes f (i.view a) (j.view ((link env).run sem a s).1))
    (priv : ∀ env, (link env).internal = true) : Releases i j link :=
  transfer f ok (fun | .audit => false | .published => true) (by
    intro ch keep env
    cases ch with
    | audit => contradiction
    | published => exact quiet_ok .published _ (internal_quiet _ (priv env)))

/-- Keep at most 64 releases even when a loop visits the drop many times. -/
def limit := 64

private def take : Nat → Mark → Mark
  | 0, .pair .. => .unknown
  | n+1, .pair b t => .pair b (take n t)
  | _, m => m

private theorem take_ok {root t : Tree} {m : Mark} (h : Holds root m t) (n : Nat) :
    Holds root (take n m) t := by
  induction n generalizing m t with
  | zero => cases m <;> first | exact h | trivial
  | succ n ih =>
    cases m <;> try exact h
    cases t <;> try contradiction
    exact ⟨h.1,ih h.2⟩

private def release (visible : Bool) : Analysis :=
  Analysis.single fun m =>
    [.pair (.known (.lit 0)) (if visible then take limit (.pair m.fst.snd m.snd) else m.snd)]

private theorem release_ok (b : Buffer) (t : Tree) (fuel : Nat) (visible : Bool) :
    Describes (release visible fuel) (.pair (.pair (.atom b.spare) (.words b.data)) t)
      (.pair (.atom 0) (if visible then .pair (.words b.data) t else t)) := by
  apply Describes.single
  intro root m h
  refine ⟨_,List.mem_singleton_self _,known_ok rfl,?_⟩
  cases visible with
  | false => exact h.snd
  | true => exact take_ok (show Holds root (.pair m.fst.snd m.snd) (.pair (.words b.data) t)
      from ⟨h.fst.snd,h.snd⟩) _

/-- Exclude exactly the explicit refusal. If a transfer has lost the
sum tag altogether, retaining its unknown outcome is still sound. -/
private def ready (f : Flow) : Flow := fun m =>
  (f m).filter fun | .inr _ => false | _ => true

private theorem ready_ok {f : Flow} {x : Tree} (b : Buffer) (n s : Nat)
    (ok : Describes f x ((sum pendingSize bufferSize).view (b.reserve n s)))
    (clear : Clear ((Prog.prim (.reserve n)).history sem observe b s)) :
    Describes (ready f) x ((sum pendingSize bufferSize).view (b.reserve n s)) := by
  cases choice : b.reserve n s with
  | inl ticket =>
    rw [choice] at ok
    intro root m h
    obtain ⟨y,mem,hv⟩ := ok root m h
    refine ⟨y,List.mem_filter.mpr ⟨mem,?_⟩,hv⟩
    cases y <;> first | rfl | contradiction
  | inr old =>
    simp only [Prog.history,observe,sem,choice] at clear
    contradiction

private def primitiveFlow {A B : Type} (funded : Bool) (op : Op A B) : Flow :=
  let f := Transfer.primitive op
  if funded then
    match op with
    | .reserve _ | .request _ => ready f
    | _ => f
  else f

private theorem primitiveFlow_ok (funded : Bool) (op : Op α β) (a : α) (s : Nat)
    (clear : funded = true → Clear ((Prog.prim op).history sem observe a s)) :
    Describes (primitiveFlow funded op) ((inputSize op).view a)
      ((outputSize op).view (sem op a s).1) := by
  have ok := Transfer.primitive_ok op a s
  cases funded with
  | false => exact ok
  | true =>
    cases op
    case reserve n => exact ready_ok a n s ok (clear rfl)
    case request n => exact ready_ok a.1 (min a.2.toNat n) s ok (clear rfl)
    all_goals exact ok

def primitive {A B : Type} (op : Op A B) :
    Releases (inputSize op) (outputSize op) (fun _ => .prim op) :=
  match op with
  | .drop => {
    analyze _ := fun | .audit => release true | .published => release false
    sound_if := by
      intro _ ch _ fuel b _ t _
      cases ch
      · exact release_ok b t fuel true
      · exact release_ok b t fuel false }
  | .publish => {
    analyze _ _ := release true
    sound_if := by
      intro _ ch _ fuel b _ t _
      cases ch <;> exact release_ok b t fuel true }
  | op => closedIf (.prim op) (fun funded => primitiveFlow funded op) (fun funded => primitiveFlow_ok funded op)

def seq {p : Providers → Prog Op α β} {q : Providers → Prog Op β γ}
    (x : Releases i j p) (y : Releases j k q) (left right : Nat) :
    Releases i k (fun e => (p e).seq (q e)) where
  analyze funded ch := Analysis.seq left right (x.analyze funded ch) (y.analyze funded ch)
  sound_if funded ch e n a s t clear := by
    let r := (p e).run sem a s
    rw [Prog.history,record_append]
    simp only [Prog.history,clear_append] at clear
    exact Describes.seq (fun fuel => x.sound_if funded ch e fuel a s t (fun h => (clear h).1))
      (fun fuel => y.sound_if funded ch e fuel r.1 (r.2.cells.remaining s) _ (fun h => (clear h).2))
      left right n

/-- Swap the bystander and the observation stack before and after a
transfer on the first operand. -/
private def rotate (m : Mark) : Mark := .pair (.pair m.fst.fst m.snd) m.fst.snd

private theorem rotate_ok {root x y t : Tree} {m : Mark}
    (h : Holds root m (.pair (.pair x y) t)) :
    Holds root (rotate m) (.pair (.pair x t) y) :=
  ⟨⟨h.fst.fst,h.snd⟩,h.fst.snd⟩

def first {p : Providers → Prog Op α β} (x : Releases i j p) :
    Releases (pair i k) (pair j k) (fun e => .first (p e)) where
  analyze funded ch fuel m := (Analysis.first (x.analyze funded ch) fuel (rotate m)).map rotate
  sound_if funded ch e fuel a s t clear := by
    intro root m h
    obtain ⟨y,mem,hv⟩ := Describes.first (fun n => x.sound_if funded ch e n a.1 s t clear)
      (k.view a.2) fuel root _ (rotate_ok h)
    exact ⟨_,List.mem_map.mpr ⟨y,mem,rfl⟩,rotate_ok hv⟩

def call {p : Providers → Prog Op α β} (x : Releases i j p) :
    Releases i j (fun e => .call (p e)) where
  analyze funded ch := Analysis.call (x.analyze funded ch)
  sound_if funded ch e n a s t clear := Describes.call (fun f => x.sound_if funded ch e f a s t clear) n

def branch {p : Providers → Prog Op α γ} {q : Providers → Prog Op β γ}
    (x : Releases i k p) (y : Releases j k q) (left right : Nat) :
    Releases (sum i j) k (fun e => .branch (p e) (q e)) where
  analyze funded ch n m := Analysis.across (Analysis.branch left right (x.analyze funded ch) (y.analyze funded ch))
    (1 + left + right) n (Flow.dist m)
  sound_if funded ch e n a s t clear := by
    intro root m h
    cases a with
    | inl a =>
      obtain ⟨u,mem,hu⟩ := Describes.distLeft (i.view a) t root m h
      exact Analysis.across_sound
        (Describes.branchLeft (fun fuel => x.sound_if funded ch e fuel a s t clear)
          (y.analyze funded ch) left right) _ _ mem hu
    | inr b =>
      obtain ⟨u,mem,hu⟩ := Describes.distRight (j.view b) t root m h
      exact Analysis.across_sound
        (Describes.branchRight (fun fuel => y.sound_if funded ch e fuel b s t clear)
          (x.analyze funded ch) left right) _ _ mem hu

/-- The iteration proof takes a total step. Complete it on unreachable
inputs by substituting a sufficiently large pool only on refused histories.
This substitution occurs exclusively in the proof. -/
private noncomputable def cells (funded : Bool) (p : Prog Op α α) (a : α) (s : Nat) :
    {k // funded = true → Clear (p.history sem observe a k)} :=
  if h : funded = true → Clear (p.history sem observe a s) then ⟨s,h⟩
  else ⟨(exists_clear p a).choose, fun _ => (exists_clear p a).choose_spec⟩

private noncomputable def step (funded : Bool) (ch : Channel) (p : Prog Op α α)
    (x : α × Tree) (s : Nat) : (α × Tree) × Usage :=
  let k := (cells funded p x.1 s).1
  let r := p.run sem x.1 k
  ((r.1,record ch x.2 (p.history sem observe x.1 k)),r.2)

private theorem steps (funded : Bool) (ch : Channel) (p : Prog Op α α)
    (count : Nat) (a : α) (s : Nat) (t : Tree)
    (clear : funded = true →
      Clear (Prog.historyLoop (p.run sem) (p.history sem observe) count a s)) :
    (Prog.iter (step funded ch p) count (a,t) s).1 =
    ((Prog.iter (p.run sem) count a s).1,
      record ch t (Prog.historyLoop (p.run sem) (p.history sem observe) count a s)) := by
  induction count generalizing a s t with
  | zero => rfl
  | succ n ih =>
    simp only [Prog.historyLoop,clear_append] at clear
    have head : funded = true → Clear (p.history sem observe a s) := fun h => (clear h).1
    have same : (cells funded p a s).1 = s := by rw [cells,dite_eq_left head]
    simp only [Prog.iter,Prog.thenRun,step,same,Prog.historyLoop,record_append]
    rw [ih _ _ _ (fun h => (clear h).2)]

def loop {p : Providers → Prog Op α α} (x : Releases i i p) (count weight : Nat) :
    Releases i i (fun e => .loop count (p e)) where
  analyze funded ch := Analysis.loop count weight (x.analyze funded ch)
  sound_if funded ch e fuel a s t clear := by
    have h := Analysis.loop_sound (fun v : α × Tree => Tree.pair (i.view v.1) v.2)
      (step funded ch (p e)) (x.analyze funded ch)
      (fun n v k => x.sound_if funded ch e n v.1 _ v.2 (cells funded (p e) v.1 k).2)
      count weight fuel (a,t) s
    rw [steps _ _ _ _ _ _ _ clear] at h
    exact h

end Releases
end Lorenz.Static
