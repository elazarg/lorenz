import Lorenz.Wasm.Bindings
import Lorenz.Wasm.Rewrite

/-!
# Checking shared word computations

Read each decoded instruction group with symbolic slots. Every assignment
has to be total, even a dead assignment. First try equality in lockstep.
An optional bounded projection can also compare different schedules by
collecting affine coefficients after each substitution.
-/
namespace Lorenz.Wasm.Kernel.Block

abbrev Decoded (slot : Nat) (body : Body) := {b : Block //
  ∀ env, body.eval env slot = some (b.eval env slot)}

-- Allocate a fresh symbolic slot for each assignment. Physical slots may
-- be reused after evaluation of the right hand side. Only initialized
-- slots have a current version, and every version precedes the next write.
private abbrev Versions := Std.HashMap Nat Nat

private def version (σ : Versions) (i : Nat) := σ[i]?.getD i

private def names (σ : Versions) : Scope := fun i => .var (version σ i)

private def Tracks (slot fresh : Nat) (σ : Versions) (actual symbolic : Env) :=
  ∀ i, i < slot → version σ i < fresh ∧ actual i = symbolic (version σ i)

private theorem Tracks.write {slot fresh : Nat} {σ : Versions} {actual symbolic : Env}
    (ok : Tracks slot fresh σ actual symbolic) (dst width : Nat)
    (old : ∀ j, j < width → j ≠ dst → j < slot) (v : Word) :
    Tracks width (fresh+1) (σ.insert dst fresh) (store actual dst v) (store symbolic fresh v) := by
  intro j hj
  by_cases h : j = dst
  · subst j
    simp [version,store]
  · have stable : version (σ.insert dst fresh) j = version σ j := by
      simp [version,Std.HashMap.getElem?_insert,Ne.symm h]
    obtain ⟨lt,eq⟩ := ok j (old j hj h)
    rw [stable]
    exact ⟨Nat.lt_succ_of_lt lt,by simp [store,h,Nat.ne_of_lt lt,eq]⟩

private def groups (slot fresh : Nat) (σ : Versions) : Nat → (body : Body) →
    Scalar.Check {b : Block // ∀ actual symbolic, Tracks slot fresh σ actual symbolic →
      body.eval actual slot = some (b.eval symbolic fresh)}
  | _, .ret e => do
    let ⟨t,ht⟩ ← reifyAt (names σ) slot e
    return ⟨⟨[],t⟩,fun a b ok => ht b a (fun i hi => (ok i hi).2)⟩
  | 0, _ => failure
  | n+1, .save e next => do
    let ⟨t,ht⟩ ← reifyAt (names σ) slot e
    let ⟨b,hb⟩ ← groups (slot+1) (fresh+1) (σ.insert slot fresh) n next
    return ⟨prepend fresh t b,by
      intro a s ok
      rw [prepend_eval,Body.eval,ht s a (fun i hi => (ok i hi).2)]
      exact hb _ _ (ok.write slot (slot+1) (by intros; omega) _)⟩
  | n+1, .update i e next => do
    guard (i < slot)
    let ⟨t,ht⟩ ← reifyAt (names σ) slot e
    let ⟨b,hb⟩ ← groups slot (fresh+1) (σ.insert i fresh) n next
    return ⟨prepend fresh t b,by
      intro a s ok
      rw [prepend_eval,Body.eval,ht s a (fun j hj => (ok j hj).2)]
      exact hb _ _ (ok.write i slot (fun _ h _ => h) _)⟩

private def expanded (slot : Nat) (body : Body) : Option (Decoded slot body) := do
  let (⟨t,ok⟩,_) ← (reconstruct Scalar.Term.var slot body).run 1048576
  return ⟨⟨[],t⟩,ok⟩

private def compact (slot : Nat) (body : Body) : Option (Decoded slot body) := do
  let (⟨b,ok⟩,_) ← (groups slot slot ∅ maxAssignments body).run 1048576
  return ⟨b,fun env => ok env env (by intro i hi; simp [version,hi])⟩

/-- Prefer the form used by the source. Substitution may reveal a safe
divisor in an earlier slot, while separate groups avoid expansion. -/
def read (slot : Nat) (body : Body) (small : Bool) : Option (Decoded slot body) :=
  if small then expanded slot body <|> compact slot body
  else compact slot body <|> expanded slot body

-- Canonical ordering renders subterms for tie breaking. Restrict that
-- extra work to small expressions when it may run at every slot.
private def canonical (t : Term) :=
  if Affine.fits 128 [t] then (simplify t).canonical else t

private theorem canonical_ok (t : Term) (env : Env) : (canonical t).eval env = t.eval env := by
  unfold canonical
  split
  · rw [Scalar.Term.canonical_eval,simplify_ok]
  · rfl

private def instantiate (σ : Scope) (t : Term) :
    Scalar.Check {u : Term // ∀ env, u.eval env = t.eval (σ.eval env)} := do
  let substituted := t.subst σ
  substituted.check .linked
  return ⟨Affine.compress (canonical substituted),by
    intro env
    rw [Affine.compress_ok,canonical_ok]
    exact Scalar.Term.subst_eval t σ env⟩

private def projectFrom (out : Term) (σ : Scope) (slot : Nat) : (ts : List Term) →
    Scalar.Check {t : Term // ∀ env, t.eval env = out.eval (run (σ.eval env) slot ts)}
  | [] => instantiate σ out
  | rhs :: rest => do
    let ⟨term,ht⟩ ← instantiate σ rhs
    let ⟨result,ok⟩ ← projectFrom out (σ.put slot term) (slot+1) rest
    return ⟨result,by
      intro env
      rw [ok,Scope.eval_put,ht,run]⟩

private def projectM (b : Block) (slot : Nat) :
    Scalar.Check {t : Term // ∀ env, t.eval env = b.eval env slot} :=
  if empty : b.writes = [] then pure ⟨b.out,by simp [eval,empty,run]⟩
  else projectFrom b.out Scalar.Term.var slot b.writes

def project (b : Block) (slot : Nat) : Option {t : Term // ∀ env, t.eval env = b.eval env slot} :=
  ((b.projectM slot).run 65536).map Prod.fst

private def linked : Scalar.Projection := fun params p => do
  let ⟨b,hb⟩ ← ofFormula .linked params p
  let ⟨t,ht⟩ ← b.projectM params.length
  return ⟨t,fun xs => (hb xs).trans (ht (Scalar.values xs)).symm⟩

/-- The symbolic interpreter, lowering and all linked callees share one
work counter. Only a published result can be used in contract mode. -/
def extract (h : Scalar.Helper) (view : Scalar.View) : Scalar.Check {b : Block //
    ∀ xs, (h.run xs).1 = b.eval (Scalar.values xs) h.params.length} := do
  let ⟨p,proof⟩ ← h.shared view linked
  let ⟨b,ok⟩ ← ofFormula view h.params p
  return ⟨b,fun xs => (proof xs).trans (ok xs)⟩

-- Avoid rerunning the full case splitter on every slot of a large module.
private def agrees (x y : Term) :=
  if x = y then true else
  let a := simplify x
  let b := simplify y
  decide (a = b) || Affine.same a b || (Affine.fits 128 [a,b] && a.agrees b)

private theorem agrees_ok {x y : Term} (h : agrees x y) (env : Env) :
    x.eval env = y.eval env := by
  unfold agrees at h
  split at h
  · subst y; rfl
  rw [← simplify_ok x env,← simplify_ok y env]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (eq | eq) | eq
  · rw [eq]
  · exact Affine.same_sound eq env
  · exact Scalar.Term.agrees_sound eq.2 env

private def aligned : List Term → List Term → Bool
  | [],[] => true
  | x::xs,y::ys => agrees x y && aligned xs ys
  | _,_ => false

private theorem aligned_ok {xs ys : List Term} (h : aligned xs ys) (env : Env) (slot : Nat) :
    run env slot xs = run env slot ys := by
  induction xs generalizing ys env slot with
  | nil => cases ys <;> simp_all [aligned]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [aligned,Bool.and_eq_true] at h
      rw [run,run,agrees_ok h.1]
      exact ih h.2 _ _

def compare (x y : Block) (slot : Nat) : Option {_ok : Unit //
    ∀ env, x.eval env slot = y.eval env slot} := do
  if ok : x.writes ≠ [] ∧ aligned x.writes y.writes ∧ agrees x.out y.out then
    return ⟨(),by
      intro env
      rw [eval,eval,aligned_ok ok.2.1,agrees_ok ok.2.2]⟩
  let ⟨a,ha⟩ ← x.project slot
  let ⟨b,hb⟩ ← y.project slot
  if eq : same a b then
    return ⟨(),by
      intro env
      rw [← ha,← hb]
      exact same_sound eq env⟩
  failure

end Lorenz.Wasm.Kernel.Block
