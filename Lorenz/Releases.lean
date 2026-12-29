import Lorenz.Interface
import Lorenz.Trace
import Lorenz.Iteration

/-!
# Following observable releases through a client

Pair the usual abstract state with a stack of arrays in release order,
newest first. This second component exists only in the proof and the
optional analysis. In the audit channel a call forgets the stack because
its implementation may drop private buffers. Only the enclosing pool can
publish, so a call preserves the complete stack of published buffers.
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
  analysis : Channel → Analysis
  sound : ∀ ch env fuel a s t, Describes (analysis ch fuel) (.pair (i.view a) t)
    (.pair (j.view ((link env).run sem a s).1)
      (Releases.record ch t ((link env).history sem observe a s)))

namespace Releases

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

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

def transfer {link : Providers → Prog Op α β} (f : Flow)
    (ok : ∀ env a s, Describes f (i.view a) (j.view ((link env).run sem a s).1))
    (keep : Channel → Bool := fun _ => false)
    (same : ∀ ch, keep ch = true → ∀ env a s t,
      record ch t ((link env).history sem observe a s) = t := by intro ch h; contradiction) :
    Releases i j link where
  analysis ch := Analysis.single fun m =>
    (f (recover m.fst)).map fun y => .pair y (if keep ch then m.snd else .unknown)
  sound ch env fuel a s t := by
    apply Describes.single
    intro root m h
    obtain ⟨y,mem,hv⟩ := ok env a s root _ (recover_ok h.fst)
    refine ⟨_, List.mem_map.mpr ⟨y,mem,rfl⟩, hv, ?_⟩
    split
    · rename_i yes
      rw [same ch yes]
      exact h.snd
    · trivial

def closed (p : Prog Op α β) (f : Flow)
    (ok : ∀ a s, Describes f (i.view a) (j.view (p.run sem a s).1)) :
    Releases i j (fun _ => p) :=
  transfer f (fun _ => ok) (fun ch => quiet ch p) (fun ch same _ => quiet_ok ch p same)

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

def primitive {A B : Type} (op : Op A B) :
    Releases (inputSize op) (outputSize op) (fun _ => .prim op) :=
  match op with
  | .drop => {
    analysis := fun | .audit => release true | .published => release false
    sound := by
      intro ch _ fuel b _ t
      cases ch
      · exact release_ok b t fuel true
      · exact release_ok b t fuel false }
  | .publish => {
    analysis := fun _ => release true
    sound := by
      intro ch _ fuel b _ t
      cases ch <;> exact release_ok b t fuel true }
  | op => closed (.prim op) (Transfer.primitive op) (Transfer.primitive_ok op)

def seq {p : Providers → Prog Op α β} {q : Providers → Prog Op β γ}
    (x : Releases i j p) (y : Releases j k q) (left right : Nat) :
    Releases i k (fun e => (p e).seq (q e)) where
  analysis ch := Analysis.seq left right (x.analysis ch) (y.analysis ch)
  sound ch e n a s t := by
    let r := (p e).run sem a s
    rw [Prog.history,record_append]
    exact Describes.seq (fun fuel => x.sound ch e fuel a s t)
      (fun fuel => y.sound ch e fuel r.1 (r.2.cells.remaining s) _) left right n

/-- Swap the bystander and the observation stack before and after a
transfer on the first operand. -/
private def rotate (m : Mark) : Mark := .pair (.pair m.fst.fst m.snd) m.fst.snd

private theorem rotate_ok {root x y t : Tree} {m : Mark}
    (h : Holds root m (.pair (.pair x y) t)) :
    Holds root (rotate m) (.pair (.pair x t) y) :=
  ⟨⟨h.fst.fst,h.snd⟩,h.fst.snd⟩

def first {p : Providers → Prog Op α β} (x : Releases i j p) :
    Releases (pair i k) (pair j k) (fun e => .first (p e)) where
  analysis ch fuel m := (Analysis.first (x.analysis ch) fuel (rotate m)).map rotate
  sound ch e fuel a s t := by
    intro root m h
    obtain ⟨y,mem,hv⟩ := Describes.first (fun n => x.sound ch e n a.1 s t)
      (k.view a.2) fuel root _ (rotate_ok h)
    exact ⟨_,List.mem_map.mpr ⟨y,mem,rfl⟩,rotate_ok hv⟩

def call {p : Providers → Prog Op α β} (x : Releases i j p) :
    Releases i j (fun e => .call (p e)) where
  analysis ch := Analysis.call (x.analysis ch)
  sound ch e n a s t := Describes.call (fun f => x.sound ch e f a s t) n

def branch {p : Providers → Prog Op α γ} {q : Providers → Prog Op β γ}
    (x : Releases i k p) (y : Releases j k q) (left right : Nat) :
    Releases (sum i j) k (fun e => .branch (p e) (q e)) where
  analysis ch n m := Analysis.across (Analysis.branch left right (x.analysis ch) (y.analysis ch))
    (1 + left + right) n (Flow.dist m)
  sound ch e n a s t := by
    intro root m h
    cases a with
    | inl a =>
      obtain ⟨u,mem,hu⟩ := Describes.distLeft (i.view a) t root m h
      exact Analysis.across_sound
        (Describes.branchLeft (fun fuel => x.sound ch e fuel a s t) (y.analysis ch) left right) _ _ mem hu
    | inr b =>
      obtain ⟨u,mem,hu⟩ := Describes.distRight (j.view b) t root m h
      exact Analysis.across_sound
        (Describes.branchRight (fun fuel => y.sound ch e fuel b s t) (x.analysis ch) left right) _ _ mem hu

private def step (ch : Channel) (p : Prog Op α α) (x : α × Tree) (s : Nat) : (α × Tree) × Usage :=
  let r := p.run sem x.1 s
  ((r.1,record ch x.2 (p.history sem observe x.1 s)),r.2)

private theorem steps (ch : Channel) (p : Prog Op α α) (count : Nat) (a : α) (s : Nat) (t : Tree) :
    (Prog.iter (step ch p) count (a,t) s).1 =
    ((Prog.iter (p.run sem) count a s).1,
      record ch t (Prog.historyLoop (p.run sem) (p.history sem observe) count a s)) := by
  induction count generalizing a s t with
  | zero => rfl
  | succ n ih =>
    simp only [Prog.iter,Prog.thenRun,step,Prog.historyLoop,record_append,ih]

def loop {p : Providers → Prog Op α α} (x : Releases i i p) (count weight : Nat) :
    Releases i i (fun e => .loop count (p e)) where
  analysis ch := Analysis.loop count weight (x.analysis ch)
  sound ch e fuel a s t := by
    have h := Analysis.loop_sound (fun v : α × Tree => Tree.pair (i.view v.1) v.2)
      (step ch (p e)) (x.analysis ch) (fun n v k => x.sound ch e n v.1 k v.2)
      count weight fuel (a,t) s
    rw [steps] at h
    exact h

end Releases
end Lorenz.Static
