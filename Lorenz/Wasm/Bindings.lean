import Lorenz.Wasm.Affine
import Lorenz.Wasm.Decode

/-!
# Word formulas with shared bindings

Number assignments in evaluation order, keeping a distinct fresh slot
for each computed word. Aliases and constants can be copied directly.
Branch arms have disjoint slot ranges. The result of either arm can
still be read after executing the other because it mentions only older
slots. These operations are pure and total in the source language.
-/
namespace Lorenz.Wasm.Kernel

structure Block where
  writes : List Term
  out : Term

namespace Block

def run (env : Env) (slot : Nat) : List Term → Env
  | [] => env
  | t :: rest => run (store env slot (t.eval env)) (slot+1) rest

def eval (b : Block) (env : Env) (slot : Nat) := b.out.eval (run env slot b.writes)

private theorem below (env : Env) (slot : Nat) (ts : List Term) :
    ∀ i, i < slot → run env slot ts i = env i := by
  induction ts generalizing slot env with
  | nil => intros; rfl
  | cons t rest ih =>
    intro i lt
    rw [run,ih _ _ i (by omega)]
    exact ite_eq_right (Nat.ne_of_lt lt)

private theorem append (env : Env) (slot : Nat) (xs ys : List Term) :
    run env slot (xs ++ ys) = run (run env slot xs) (slot + xs.length) ys := by
  induction xs generalizing slot env with
  | nil => rfl
  | cons t rest ih =>
    rw [List.cons_append,run,run,ih,List.length_cons]
    congr 1
    omega

/-- A position is fresh when the value is insensitive to changes there
or at any later position. -/
private def Before (slot : Nat) (t : Term) :=
  ∀ a b : Env, (∀ i, i < slot → a i = b i) → t.eval a = t.eval b

private theorem Before.weaken {slot n : Nat} {t : Term} (h : Before slot t) (le : slot ≤ n) :
    Before n t :=
  fun a b agree => h a b (fun i hi => agree i (Nat.lt_of_lt_of_le hi le))

private def Safe (slot : Nat) (b : Block) := Before (slot + b.writes.length) b.out

-- When the last instruction just returns the last assigned slot, the
-- computation itself can serve as the result.
def prepend (slot : Nat) (t : Term) (b : Block) : Block :=
  if b.writes = [] ∧ b.out = .var slot then ⟨[],t⟩ else ⟨t :: b.writes,b.out⟩

theorem prepend_eval (slot : Nat) (t : Term) (b : Block) (env : Env) :
    (prepend slot t b).eval env slot = b.eval (store env slot (t.eval env)) (slot+1) := by
  unfold prepend
  split
  · rename_i h
    simp [eval,h.1,h.2,run,Scalar.Term.eval,store]
  · rfl

private theorem prepend_safe {slot : Nat} {t : Term} {b : Block}
    (ht : Before slot t) (hb : Safe (slot+1) b) : Safe slot (prepend slot t b) := by
  unfold prepend
  split
  · exact ht
  · simp only [Safe,List.length_cons] at hb ⊢
    rwa [show slot + (b.writes.length + 1) = slot + 1 + b.writes.length by omega]

private def join (c : Term) (x y : Block) : Block :=
  ⟨x.writes ++ y.writes,.select c x.out y.out⟩

private theorem join_safe {slot : Nat} {t : Term} {x y : Block}
    (ht : Before slot t) (hx : Safe slot x) (hy : Safe (slot + x.writes.length) y) :
    Safe slot (join t x y) := by
  simp only [join,Safe,List.length_append,← Nat.add_assoc] at *
  intro a b agree
  rw [Scalar.Term.eval,Scalar.Term.eval,hy a b agree,
    Before.weaken hx (Nat.le_add_right ..) a b agree,Before.weaken ht (by omega) a b agree]

private theorem join_eval {slot : Nat} {c : Term} {x : Block}
    (hc : Before slot c) (hx : Safe slot x) (y : Block) (env : Env) :
    (join c x y).eval env slot =
      if c.eval env != 0 then x.eval env slot
      else y.eval (run env slot x.writes) (slot + x.writes.length) := by
  simp only [join,eval,Scalar.Term.eval]
  rw [hc _ env (below _ _ _),append,hx _ _ (below _ _ _)]

private abbrev Names := String → Term
private def binds (σ : Names) (env : Env) : Scalar.Env := fun k => (σ k).eval env
private def set (σ : Names) (k : String) (v : Term) : Names :=
  fun j => if j = k then v else σ j

private def Ready (σ : Names) (slot : Nat) := ∀ k, Before slot (σ k)

private theorem Ready.subst {σ : Names} {slot : Nat} (h : Ready σ slot) (t : Scalar.Term String) :
    Before slot (t.subst σ) := by
  intro a b agree
  rw [Scalar.Term.subst_eval,Scalar.Term.subst_eval]
  exact congrArg (fun e => t.eval e) (funext fun k => h k a b agree)

private theorem Ready.weaken {σ : Names} {slot n : Nat} (h : Ready σ slot) (le : slot ≤ n) :
    Ready σ n := fun k => (h k).weaken le

private theorem Ready.set {σ : Names} {slot : Nat} (h : Ready σ slot)
    (k : String) {t : Term} (ht : Before slot t) : Ready (set σ k t) slot := by
  intro j
  unfold Block.set
  split
  · exact ht
  · exact h j

private theorem aliases (σ : Names) (k : String) (x : Scalar.Term String) (env : Env) :
    binds (set σ k (x.subst σ)) env = Scalar.put (binds σ env) k (x.eval (binds σ env)) := by
  funext j
  simp only [binds,set,Scalar.put]
  split
  · exact Scalar.Term.subst_eval ..
  · rfl

private theorem assigned {σ : Names} {slot : Nat} (h : Ready σ slot)
    (k : String) (x : Scalar.Term String) (env : Env) :
    binds (set σ k (.var slot)) (store env slot ((x.subst σ).eval env)) =
      Scalar.put (binds σ env) k (x.eval (binds σ env)) := by
  funext j
  simp only [binds,set,Scalar.put]
  split
  · simp [Scalar.Term.eval,store,Scalar.Term.subst_eval]
    rfl
  · exact h j _ _ (fun _ lt => ite_eq_right (Nat.ne_of_lt lt))

private def atom : Term → Bool
  | .lit _ | .var _ => true
  | _ => false

private def lower (view : Scalar.View) : Nat → (p : Scalar.Formula) → (σ : Names) →
    (slot : Nat) → Ready σ slot → Scalar.Check {b : Block // Safe slot b ∧
      ∀ env, b.eval env slot = p.eval (binds σ env)}
  | 0,_,_,_,_ => failure
  | _+1,.value t,σ,_,h => do
    Scalar.visit
    let out := t.subst σ
    out.check view
    return ⟨⟨[],out⟩,h.subst t,fun env => Scalar.Term.subst_eval ..⟩
  | d+1,.save name rhs rest,σ,slot,h => do
    Scalar.visit
    let t := rhs.subst σ
    t.check view
    if atom t then
      let ⟨b,ok,eq⟩ ← lower view d rest (set σ name t) slot (h.set name (h.subst rhs))
      return ⟨b,ok,by
        intro env
        rw [eq,aliases]
        rfl⟩
    guard (slot < maxLocals)
    have fresh : Before (slot+1) (.var slot) := fun _ _ e => e slot (Nat.lt_succ_self _)
    let ready := (h.weaken (Nat.le_succ _)).set name fresh
    let ⟨b,ok,eq⟩ ← lower view d rest (set σ name (.var slot)) (slot+1) ready
    return ⟨prepend slot t b,prepend_safe (h.subst rhs) ok,by
      intro env
      rw [prepend_eval,eq,assigned h]
      rfl⟩
  | d+1,.branch c x y,σ,slot,h => do
    Scalar.visit
    let ⟨a,ha,ea⟩ ← lower view d x σ slot h
    let ⟨b,hb,eb⟩ ← lower view d y σ (slot + a.writes.length) (h.weaken (Nat.le_add_right ..))
    let out := join (c.subst σ) a b
    out.out.check view
    return ⟨out,join_safe (h.subst c) ha hb,by
      intro env
      have stable : binds σ (run env slot a.writes) = binds σ env :=
        funext fun k => h k _ _ (below _ _ _)
      rw [join_eval (h.subst c) ha,ea,eb,stable,Scalar.Term.subst_eval]
      rfl⟩

private theorem parameters (names : List String) : Ready (Scalar.argument names) names.length := by
  intro k a b agree
  unfold Scalar.argument
  split
  · rename_i eq
    exact agree _ (List.idxOf?_eq_some_iff.mp eq).choose
  · rfl

/-- The depth limit also bounds traversal of branching suffixes. -/
def ofFormula (view : Scalar.View) (params : List String) (p : Scalar.Formula) :
    Scalar.Check {b : Block // ∀ xs,
      p.eval (Scalar.bind params xs) = b.eval (Scalar.values xs) params.length} := do
  let ⟨b,_,ok⟩ ← lower view 1024 p (Scalar.argument params) params.length (parameters _)
  return ⟨b,fun xs => (ok (Scalar.values xs)).symm⟩

end Block
end Lorenz.Wasm.Kernel
