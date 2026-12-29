import Lorenz.ScalarExpr

/-! A successful symbolic evaluation produces a term together with a proof.
The evaluation budget only affects whether a proof can be found. -/
namespace Lorenz.Scalar

def visit : Check Unit := do
  let n+1 ← get | failure
  set n

def Term.nodes : Term α → Nat
  | .lit _ | .var _ => 1
  | .unary _ x => x.nodes + 1
  | .bin _ x y => x.nodes + y.nodes + 1
  | .select c x y => c.nodes + x.nodes + y.nodes + 1

/-- Count expanded occurrences, stopping at the limit even on a shared
tree whose unfolded size is much larger than the caller can afford. -/
def Term.remaining : Nat → List (Term α) → Option Nat
  | n, [] => some n
  | 0, _ :: _ => none
  | n+1, t :: ts =>
    match t with
    | .lit _ | .var _ => remaining n ts
    | .unary _ x => remaining n (x :: ts)
    | .bin _ x y => remaining n (x :: y :: ts)
    | .select c x y => remaining n (c :: x :: y :: ts)

def Term.check (t : Term α) (view : View := .contract) : Check Unit := do
  let n ← get
  let cap := min n (if view == .contract then 1024 else 4096)
  let some left := Term.remaining cap [t] | failure
  set (n - (cap - left))

def Formula.assign (mode : Extraction) (k : String) (x : Term String) (tail : Formula) :
    Check {p : Formula // ∀ env, p.eval env = tail.eval (put env k (x.eval env))} := do
  if mode.project.isSome then
    x.check mode.view
    return ⟨.save k x tail,fun _ => rfl⟩
  match h : tail with
  | .value t =>
    let σ := fun key => if key = k then x else Term.var key
    let u := t.subst σ
    u.check mode.view
    return ⟨.value u, by
      intro env
      simp only [h,Formula.eval,u,Term.subst_eval]
      apply congrArg (fun e => t.eval e)
      funext key
      simp only [σ,put]
      split <;> rfl⟩
  | _ => failure

def Formula.choose (mode : Extraction) (c : Term String) (x y : Formula) :
    Check {p : Formula // ∀ env, p.eval env =
      if c.eval env != 0 then x.eval env else y.eval env} := do
  if mode.project.isSome then
    c.check mode.view
    return ⟨.branch c x y,fun _ => rfl⟩
  match hx : x,hy : y with
  | .value a,.value b =>
    (Term.select c a b).check mode.view
    return ⟨.value (.select c a b),by intro env; rw [hx,hy]; rfl⟩
  | _,_ => failure

private def termAt (terms : List (Term String)) (i : Nat) : Term String :=
  terms[i]?.getD (.lit 0)

private theorem terms_eval (ts : List (Term String)) (env : Env) :
    values (ts.map (Term.eval env)) = fun i => (termAt ts i).eval env := by
  funext i
  simp only [values, termAt, List.getElem?_map]
  cases ts[i]? <;> rfl

def Helper.formula (h : Helper) (view : View) (project : Option Projection := none) :
    Check {t : Term Nat // ∀ xs, (h.run xs).1 = t.eval (values xs)} :=
  match eq : h.result with
  | some t => pure ⟨t,fun xs => h.correct xs t eq⟩
  | none => match view with
    | .contract => failure
    | .linked => match project with
      | none => h.implementation .linked
      | some lower => do
        let ⟨p,hp⟩ ← h.shared .linked lower
        let ⟨t,ok⟩ ← lower h.params p
        return ⟨t,fun xs => (hp xs).trans (ok xs)⟩

mutual
def Expr.symbol (e : Expr) (view : View := .contract)
    (project : Option Projection := none) : Check { t : Term String // ∀ env, e.eval env = t.eval env } :=
  match e with
  | .lit x => pure ⟨.lit x, fun _ => rfl⟩
  | .var name => pure ⟨.var name, fun _ => rfl⟩
  | .unary op e => do
    visit
    let ⟨t,ok⟩ ← e.symbol view project
    return ⟨.unary op t, fun env => congrArg op.eval (ok env)⟩
  | .bin op a b => do
    visit
    let ⟨x,hx⟩ ← a.symbol view project
    let ⟨y,hy⟩ ← b.symbol view project
    return ⟨.bin op x y, fun env => congr (congrArg op.eval (hx env)) (hy env)⟩
  | .select c a b => do
    visit
    let ⟨t,ht⟩ ← c.symbol view project
    let ⟨x,hx⟩ ← a.symbol view project
    let ⟨y,hy⟩ ← b.symbol view project
    return ⟨.select t x y, by
      intro env
      change (if c.eval env != 0 then a.eval env else b.eval env) = _
      rw [ht, hx, hy]
      rfl⟩
  | .call h args => do
    visit
    let ⟨body,correct⟩ ← h.formula view project
    let ⟨ts,ok⟩ ← args.symbol view project
    (body.subst (termAt ts)).check view
    return ⟨body.subst (termAt ts), by
      intro env
      change (h.run (args.run env).1).1 = _
      rw [correct _, ok, terms_eval, Term.subst_eval]⟩

def Args.symbol (args : Args) (view : View := .contract)
    (project : Option Projection := none) :
    Check { ts : List (Term String) // ∀ env, (args.run env).1 = ts.map (Term.eval env) } :=
  match args with
  | .nil => pure ⟨[], fun _ => rfl⟩
  | .cons x xs => do
    visit
    let ⟨t,h⟩ ← x.symbol view project
    let ⟨ts,ok⟩ ← xs.symbol view project
    return ⟨t :: ts, fun env => congr (congrArg List.cons (h env)) (ok env)⟩
end

end Lorenz.Scalar
