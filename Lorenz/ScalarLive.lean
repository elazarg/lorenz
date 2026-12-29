import Lorenz.ScalarExpr

/-! Bounded dependency queries for pure word results. A successful query
witnesses independence of one input. A read or a depleted traversal
budget keeps that input live. -/
namespace Lorenz.Scalar

variable {α : Type} [DecidableEq α]

def Term.avoid (k : α) : Term α → Nat → Option Nat
  | _, 0 => none
  | .lit _, n+1 => some n
  | .var name, n+1 => if k = name then none else some n
  | .unary _ x, n+1 => x.avoid k n
  | .bin _ x y, n+1 => do y.avoid k (← x.avoid k n)
  | .select c x y, n+1 => do
    let rest ← c.avoid k n
    y.avoid k (← x.avoid k rest)

/-- The inputs may differ wherever the term has no read of that input. -/
theorem Term.eval_congr (t : Term α) {e f : α → Word}
    (h : ∀ k, e k = f k ∨ ∃ n m, t.avoid k n = some m) : t.eval e = t.eval f := by
  induction t with
  | lit => rfl
  | var name =>
    rcases h name with eq | ⟨n,m,absent⟩
    · exact eq
    · cases n <;> simp [avoid] at absent
  | unary op x ih =>
    apply congrArg op.eval
    apply ih
    intro k
    rcases h k with eq | ⟨_|n,m,absent⟩
    · exact .inl eq
    · contradiction
    · exact .inr ⟨n,m,absent⟩
  | bin op x y left right =>
    simp only [eval]
    congr 1
    all_goals
      first | apply left | apply right
      intro k
      rcases h k with eq | ⟨_|n,m,absent⟩
      · exact .inl eq
      · contradiction
      · obtain ⟨w,hx,hy⟩ := Option.bind_eq_some_iff.mp absent
        first | exact .inr ⟨n,w,hx⟩ | exact .inr ⟨w,m,hy⟩
  | select c x y test left right =>
    have split (k : α) (diff : e k ≠ f k) :
        ∃ n u v m, c.avoid k n = some u ∧ x.avoid k u = some v ∧ y.avoid k v = some m := by
      obtain ⟨_|n,m,absent⟩ := (h k).resolve_left diff
      · contradiction
      · obtain ⟨u,hc,rest⟩ := Option.bind_eq_some_iff.mp absent
        obtain ⟨v,hx,hy⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨n,u,v,m,hc,hx,hy⟩
    simp only [eval]
    rw [test, left, right]
    all_goals
      intro k
      by_cases eq : e k = f k
      · exact .inl eq
      · obtain ⟨n,u,v,m,hc,hx,hy⟩ := split k eq
        first | exact .inr ⟨n,u,hc⟩ | exact .inr ⟨u,v,hx⟩ | exact .inr ⟨v,m,hy⟩

/-- In `save k x next` the old value may still occur in `x`.
The new binding shadows the old one throughout `next`. -/
def Formula.avoid (k : String) : Formula → Nat → Option Nat
  | _, 0 => none
  | .value t, n+1 => t.avoid k n
  | .save dst x next, n+1 => do
    let rest ← x.avoid k n
    if k = dst then some rest else next.avoid k rest
  | .branch c x y, n+1 => do
    let rest ← c.avoid k n
    y.avoid k (← x.avoid k rest)

private theorem Term.agree {t : Term String} {k : String} {n m : Nat}
    (absent : t.avoid k n = some m) {e f : Env} (h : ∀ i, i ≠ k → e i = f i) :
    t.eval e = t.eval f := by
  apply t.eval_congr
  intro i
  by_cases eq : i = k
  · subst i
    exact .inr ⟨n,m,absent⟩
  · exact .inl (h i eq)

theorem Formula.eval_avoid {t : Formula} {k : String} {n m : Nat}
    (absent : t.avoid k n = some m) {e f : Env} (h : ∀ i, i ≠ k → e i = f i) :
    t.eval e = t.eval f := by
  induction t generalizing n m e f with
  | value t =>
    cases n with
    | zero => contradiction
    | succ n => exact Term.agree (t := t) (n := n) absent h
  | save dst x next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨u,hx,rest⟩ := Option.bind_eq_some_iff.mp absent
      simp only [eval, Term.agree hx h]
      by_cases eq : k = dst
      · subst dst
        congr 1
        funext i
        by_cases same : i = k <;> simp [put, same, h]
      · rw [ite_eq_right eq] at rest
        apply ih rest
        intro i ne
        simp [put,h i ne]
  | branch c x y left right =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨u,hc,rest⟩ := Option.bind_eq_some_iff.mp absent
      obtain ⟨v,hx,hy⟩ := Option.bind_eq_some_iff.mp rest
      simp only [eval, Term.agree hc h, left hx h, right hy h]

end Lorenz.Scalar
