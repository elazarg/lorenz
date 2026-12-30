import Lorenz.Wasm.Function

/-!
# Executing effect-free i32 instruction prefixes

These are individual instructions. A successful decode cannot contain a
load, store, call or indirect branch. The only early exit is a return.
Follow both the value stack and the label nesting through each selected
arm. The caller's stack is hidden below the arm's operands. A return
exits all enclosing labels, including the function itself.

Costs count executed instructions and peak guest operands and labels.
The initial stack and implicit function label are excluded. Delimiters,
validation and initialization of locals cost no instructions.
-/
namespace Lorenz.Wasm.Prefix

inductive Op where
  | const (value : Word)
  | get (i : Nat)
  | set (i : Nat)
  | eqz
  | bin (op : Bin)
  | select
  | cond (result : Bool) (yes no : List Op)
  | ret
  deriving Repr

mutual
private def eqOp (a b : Op) : Decidable (a = b) := by
  cases a <;> cases b <;> try (apply isFalse; intro h; contradiction)
  all_goals try exact .isTrue rfl
  all_goals try (rename_i x y; exact decidable_of_iff' (x = y) (by simp))
  rename_i r x y s a b
  let _ := eqList x a
  let _ := eqList y b
  exact decidable_of_iff' (r = s ∧ x = a ∧ y = b) (by simp)

private def eqList : (a b : List Op) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | x::xs, y::ys =>
    let _ := eqOp x y
    let _ := eqList xs ys
    decidable_of_iff' (x = y ∧ xs = ys) (by simp)
  | [], _::_ | _::_, [] => .isFalse (by simp)
end

instance : DecidableEq Op := eqOp

inductive Flow where
  | next (env : Env) (stack : Stack)
  | returned (status : Word)

abbrev Trace := Option (Flow × Cost)

def combine (a b : Cost) : Cost :=
  ⟨a.ops + b.ops, max a.stack b.stack, max a.control b.control⟩

private def tick (env : Env) (s : Stack) : Trace :=
  some (.next env s, ⟨1, s.length, 0⟩)

private def resume (result : Bool) (s : Stack) (out : Flow) : Option Flow :=
  match out with
  | .returned v => some (.returned v)
  | .next env cells =>
    if cells.length = result.toNat then some (.next env (cells ++ s))
    else none

mutual
def run : List Op → Env → Stack → Trace
  | [], env, s => some (.next env s, ⟨0,0,0⟩)
  | i :: tail, env, s => do
    let (out,c) ← step i env s
    match out with
    | .returned v => return (.returned v,c)
    | .next w t =>
      let (done,d) ← run tail w t
      return (done, combine c d)

def step : Op → Env → Stack → Trace
  | .const v, env, s => tick env (v::s)
  | .get i, env, s => tick env (env i::s)
  | .set i, env, v::s => tick (store env i v) s
  | .eqz, env, v::s => tick env (truth (v == 0)::s)
  | .bin op, env, b::a::s => do tick env ((← op.apply a b)::s)
  | .select, env, test::b::a::s => tick env ((if test = 0 then b else a)::s)
  | .cond result yes no, env, test::s => do
    let arm := if test = 0 then run no env [] else run yes env []
    let (out,cost) ← arm
    return (← resume result s out, ⟨1+cost.ops,s.length+cost.stack,1+cost.control⟩)
  | .ret, _, v::_ => some (.returned v,⟨1,0,0⟩)
  | _, _, _ => none
end

variable {x y : List Op} {env u : Env} {s t : Stack} {a b : Cost} {out : Flow}

theorem single (i : Op) (env : Env) (s : Stack) : run [i] env s = step i env s := by
  rw [run]
  cases h : step i env s with
  | none => rfl
  | some r =>
    rcases r with ⟨o,c⟩
    cases o <;> simp [run, combine]

private theorem assoc (a b c : Cost) : combine (combine a b) c = combine a (combine b c) := by
  simp only [combine,Nat.add_assoc,Nat.max_assoc]

private theorem append (x y : List Op) (env : Env) (s : Stack) :
    run (x ++ y) env s = (do
      let (o,c) ← run x env s
      match o with
      | .returned v => return (.returned v,c)
      | .next w t =>
        let (done,d) ← run y w t
        return (done, combine c d)) := by
  induction x generalizing env s with
  | nil =>
    cases h : run y env s <;> simp [run,h,combine]
  | cons i xs ih =>
    rw [List.cons_append,run,run]
    cases step i env s with
    | none => rfl
    | some r =>
      rcases r with ⟨o,c⟩
      cases o with
      | returned v => rfl
      | next w t =>
        simp only [bind,Option.bind_some,ih]
        cases run xs w t with
        | none => rfl
        | some r =>
          rcases r with ⟨o',c'⟩
          cases o' with
          | returned v => rfl
          | next f l =>
            cases hy : run y f l <;> simp [hy,assoc]

theorem seq (h : run x env s = some (.next u t,a)) (k : run y u t = some (out,b)) :
    run (x ++ y) env s = some (out, combine a b) := by
  rw [append,h]
  simp only [bind,Option.bind_some,k,pure]

theorem stops {v : Word} (h : run x env s = some (.returned v,a)) (y : List Op) :
    run (x ++ y) env s = some (.returned v,a) := by
  rw [append,h]
  rfl


/-- Compile an expression to individual stack instructions for comparison
with decoded code. In particular an eager select computes both values. -/
def expr : Expr → List Op
  | .const w => [.const w]
  | .get i => [.get i]
  | .eqz x => expr x ++ [.eqz]
  | .bin op x y => expr x ++ expr y ++ [.bin op]
  | .select x y c => expr x ++ expr y ++ expr c ++ [.select]
  | .branch c x y => expr c ++ [.cond true (expr x) (expr y)]

def pushCost (c : Cost) (s : Stack) : Cost := { c with stack := s.length + c.stack }

theorem positive (x : Expr) (env : Env) : 1 ≤ (x.spent env).stack := by
  induction x with
  | const | get => exact Nat.le_refl _
  | eqz _ ih => exact ih
  | bin _ _ _ h _ | select _ _ _ h _ _ | branch _ _ _ h _ _ =>
    simp only [Expr.spent,Cost.binary,Cost.select,Cost.enter]; omega

private theorem bin {v w z : Word} {op : Bin} (env : Env) (s : Stack)
    (ok : op.apply v w = some z) :
    run [.bin op] env (w::v::s) = some (.next env (z::s),⟨1,s.length+1,0⟩) := by
  rw [single,step,ok]
  rfl

private theorem branch {test v : Word} {x y : List Op} {c : Cost}
    (h : run (if test = 0 then y else x) env [] = some (.next env [v],c)) (s : Stack) :
    run [.cond true x y] env (test::s) =
      some (.next env (v::s),⟨1+c.ops,s.length+c.stack,1+c.control⟩) := by
  rw [single,step,← apply_ite (fun p => run p env []),h]
  rfl

theorem expr_run {e : Expr} {v : Word} (ok : e.eval env = some v) (s : Stack) :
    run (expr e) env s = some (.next env (v::s), pushCost (e.spent env) s) := by
  induction e generalizing s v with
  | const | get => cases ok; rfl
  | eqz x ih =>
    simp only [Expr.eval,Option.map_eq_some_iff] at ok
    obtain ⟨w,h,rfl⟩ := ok
    have z : run [.eqz] env (w::s) =
        some (.next env (truth (w == 0)::s), ⟨1,s.length+1,0⟩) := by rw [single,step]; rfl
    rw [expr,seq (ih h s) z]
    have := positive x env
    simp only [Expr.spent,pushCost,combine,Cost.unary]
    simp only [Option.some.injEq,Prod.mk.injEq,Cost.mk.injEq,true_and]
    omega
  | bin op x y hx hy =>
    simp only [Expr.eval,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨w,h,u,k,b⟩ := ok
    rw [expr,seq (seq (hx h s) (hy k (w::s))) (bin env s b)]
    simp only [Expr.spent,pushCost,combine,Cost.binary,List.length_cons]
    simp only [Option.some.injEq,Prod.mk.injEq,Cost.mk.injEq,true_and]
    omega
  | select x y c hx hy hc =>
    simp only [Expr.eval,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨w,h,u,k,t,g,rfl⟩ := ok
    have z : run [.select] env (t::u::w::s) =
        some (.next env ((if t = 0 then u else w)::s), ⟨1,s.length+1,0⟩) :=
      by rw [single,step]; rfl
    rw [expr,seq (seq (seq (hx h s) (hy k (w::s))) (hc g (u::w::s))) z]
    simp only [Expr.spent,pushCost,combine,Cost.select,List.length_cons]
    simp only [Option.some.injEq,Prod.mk.injEq,Cost.mk.injEq,true_and]
    omega
  | branch c x y hc hx hy =>
    simp only [Expr.eval,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨w,h,k⟩ := ok
    have arm : run (if w = 0 then expr y else expr x) env [] =
        some (.next env [v],if w = 0 then y.spent env else x.spent env) := by
      split <;> rename_i test
      · rw [ite_eq_left test] at k
        simpa [pushCost] using hy k []
      · rw [ite_eq_right test] at k
        simpa [pushCost] using hx k []
    rw [expr, seq (hc h s) (branch arm s)]
    simp only [Expr.spent,pushCost,combine,Cost.enter,h]
    simp only [Option.some.injEq,Prod.mk.injEq,Cost.mk.injEq,true_and]
    omega

end Lorenz.Wasm.Prefix
