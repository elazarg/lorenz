import Lorenz.ScalarLive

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
    let ⟨x,hx⟩ ← a.symbol view project
    let ⟨y,hy⟩ ← b.symbol view project
    if eq : x = y then
      return ⟨x, by
        intro env
        change (if c.eval env != 0 then a.eval env else b.eval env) = _
        simp [hx,hy,eq]⟩
    let ⟨t,ht⟩ ← c.symbol view project
    return ⟨.select t x y, by
      intro env
      change (if c.eval env != 0 then a.eval env else b.eval env) = _
      rw [ht, hx, hy]
      rfl⟩
  | .call h args => do
    visit
    let ⟨body,correct⟩ ← h.formula view project
    let needed := fun i => (body.avoid i 4096).isNone
    let ⟨ts,ok⟩ ← args.relevant needed view project
    (body.subst (termAt ts)).check view
    return ⟨body.subst (termAt ts), by
      intro env
      change (h.run (args.run env).1).1 = _
      rw [correct _, Term.subst_eval]
      apply body.eval_congr
      intro i
      cases h : body.avoid i 4096 with
      | none => exact .inl (ok env i (by simp [needed,h]))
      | some n => exact .inr ⟨4096,n,h⟩⟩

/-- Keep argument positions fixed, supplying a placeholder only where
the called term is independent of that position. -/
def Args.relevant (args : Args) (needed : Nat → Bool) (view : View)
    (project : Option Projection) :
    Check { ts : List (Term String) // ∀ env i, needed i = true →
      values (args.run env).1 i = (termAt ts i).eval env } :=
  match args with
  | .nil => pure ⟨[], by intro env i _; simp [values,Args.run,termAt,Term.eval]⟩
  | .cons x xs => do
    visit
    let ⟨t,h⟩ ← (show Check {t : Term String // ∀ env, needed 0 = true →
        x.eval env = t.eval env} from do
      if hn : needed 0 then
        let ⟨t,ok⟩ ← x.symbol view project
        return ⟨t,fun env _ => ok env⟩
      else
        return ⟨.lit 0,fun _ eq => absurd eq hn⟩)
    let ⟨ts,ok⟩ ← xs.relevant (fun i => needed (i+1)) view project
    return ⟨t :: ts, by
      intro env i hi
      cases i with
      | zero => exact h env hi
      | succ i => exact ok env i hi⟩
end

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

/-- A dead result still has a source cost. These equalities concern
answers of total word expressions only. -/
def Formula.writeExpr (mode : Extraction) (k : String) (e : Expr) (tail : Formula) :
    Check {p : Formula // ∀ env, p.eval env = tail.eval (put env k (e.eval env))} := do
  match h : tail.avoid k 4096 with
  | some _ =>
    return ⟨tail, fun _ => eval_avoid h (by intro i ne; simp [put,ne])⟩
  | none =>
    let ⟨x,hx⟩ ← e.symbol mode.view mode.project
    let ⟨out,ho⟩ ← Formula.assign mode k x tail
    return ⟨out, by intro env; rw [ho,hx]⟩

/-- Compare plain terms. Expanding a shared branch tree just to compare
the two arms could take exponential work. -/
private def Formula.equalValue : Formula → Formula → Bool
  | .value x, .value y => decide (x = y)
  | _, _ => false

def Formula.chooseExpr (mode : Extraction) (e : Expr) (x y : Formula) :
    Check {p : Formula // ∀ env, p.eval env =
      if e.eval env != 0 then x.eval env else y.eval env} := do
  if h : x.equalValue y then
    have eq : x = y := by cases x <;> cases y <;> simp_all [equalValue]
    return ⟨x, by intro env; simp [eq]⟩
  let ⟨c,hc⟩ ← e.symbol mode.view mode.project
  let ⟨out,ho⟩ ← Formula.choose mode c x y
  return ⟨out, by intro env; rw [ho,hc]⟩

end Lorenz.Scalar
