import Lorenz.Owner.Paths

/-!
# Symbolic execution preserves data and prices

Every selected leaf agrees with the procedure projection, even when a
grant is too small. The next operation sees the actual remaining cells,
including refunds and truncation at zero.
-/
namespace Lorenz.Owner
open Scalar

variable {xs : List Word} {v : Env} {n : Quantity} (len : n.eval v = xs.length)
include len

private theorem reserve_ok (spare w : Quantity) (rs : Runs) (s : Space)
    (pack : Symbol → Symbol) (put : Fact.Tree → Fact.Tree)
    (same : ∀ a, (pack a).eval xs v = put (a.eval xs v)) :
    ((Paths.reserve n spare w rs s pack).pick v).map (Leaf.eval xs v) =
      some (Plan.reserveAt (spare.eval v) (xs ++ Runs.eval rs v) (w.eval v) (s.eval v) put) := by
  simp only [Paths.reserve,Paths.pick_choose,Space.threshold_le,Plan.reserveAt,
    Quantity.eval_add,Quantity.eval_max,Runs.size_eval,len,List.length_append,Nat.two_mul]
  split
  · simp [Paths.pick,Leaf.eval,same,Symbol.eval]
  · split <;> simp [Paths.pick,Leaf.eval,same,Symbol.eval,Runs.size_eval,len]

private theorem push_ok (spare x : Quantity) (rs : Runs) (s : Space) :
    ((Paths.push n spare x rs).pick v).map (Leaf.eval xs v) =
      Plan.push.eval ((Symbol.pair (.pair (.atom spare) (.words rs)) (.atom x)).eval xs v)
        (s.eval v) := by
  simp only [Paths.push,Paths.pick_choose,Quantity.eval_lit,Symbol.eval,Plan.eval]
  by_cases h : 1 ≤ spare.eval v
  · simp [h, show 0 < spare.eval v by omega,Paths.pick,Leaf.eval,Symbol.eval]
  · simp [h, show ¬0 < spare.eval v by omega,Paths.pick,Leaf.eval,Symbol.eval,
      Runs.size_eval,len,Nat.two_mul]

set_option maxHeartbeats 1800000 in
theorem Plan.paths_ok (p : Plan) (a : Symbol) (s : Space) {r : Leaf}
    (ok : (p.paths n a s).pick v = some r) :
    p.eval (a.eval xs v) (s.eval v) = some (r.eval xs v) := by
  induction p, a, s using Plan.paths.induct n generalizing r with
  | case3 p q a s ihq ihp =>
    simp only [paths,Paths.pick_follow,Option.bind_eq_some_iff,Paths.pick,Option.some.injEq] at ok
    obtain ⟨b,h,c,k,rfl⟩ := ok
    have h1 := ihp h
    have h2 := ihq b.out b.cost k
    simp only [Space.eval_after] at h2
    rw [Plan.eval,h1]
    simp only [Leaf.eval,Bind.bind,Option.bind,pure,Charges.eval_seq]
    erw [h2]
    rfl
  | case4 p a b s ih =>
    simp only [paths,Paths.pick_follow,Option.bind_eq_some_iff,Paths.pick,Option.some.injEq] at ok
    obtain ⟨c,h,rfl⟩ := ok
    rw [Symbol.eval,Plan.eval,ih h]
    rfl
  | case13 _ _ _ _ ih | case14 _ _ _ _ ih => exact ih ok
  | case15 p a s ih =>
    simp only [paths,Paths.pick_follow,Option.bind_eq_some_iff,Paths.pick,Option.some.injEq] at ok
    obtain ⟨b,h,rfl⟩ := ok
    rw [Plan.eval,ih h]
    simp only [Leaf.eval,Charges.eval_invoke]
    rfl
  | case19 w a s =>
    simp only [paths,Paths.pick_choose,Quantity.eval_lit,Nat.le_zero,Paths.pick] at ok
    rw [Symbol.eval,Symbol.eval,Plan.eval]
    split at ok <;> rename_i h <;> cases ok <;> simp [h,Leaf.eval,Symbol.eval]
  | case20 fs e a s z h =>
    simp only [paths,h,Paths.pick,Option.some.injEq] at ok
    subst r
    simp only [Plan.eval,Symbol.substitute_ok len fs a e h,Leaf.eval,Symbol.eval,scalar_eval,
      Charges.eval_tick,Quantity.eval_lit]
  | case21 fs e a s h => simp [paths,h,Paths.pick] at ok
  | case24 k spare rs s =>
    have eq := reserve_ok len spare (.lit k) rs s id id (fun _ => rfl)
    rw [paths] at ok
    rw [ok] at eq
    exact eq.symm
  | case25 k w spare rs t s =>
    simp only [paths,Paths.pick_choose,Quantity.eval_lit] at ok
    simp only [Symbol.eval,Plan.eval]
    by_cases paid : w.eval v ≤ k
    · erw [ite_eq_left paid] at ok
      have eq := reserve_ok len spare (w.cap k) rs s (fun a => .pair a t)
        (fun a => .pair a (t.eval xs v)) (fun _ => rfl)
      rw [ok,Quantity.eval_cap,Nat.min_eq_left paid] at eq
      rw [ite_eq_left paid]
      exact eq.symm
    · erw [ite_eq_right paid] at ok
      cases ok
      rw [ite_eq_right paid]
      rfl
  | case26 =>
    cases ok
    simp [Symbol.eval,Plan.eval,Leaf.eval]
  | case28 spare rs x s =>
    have eq := push_ok len spare x rs s
    rw [paths] at ok
    rw [ok] at eq
    exact eq.symm
  | case29 => simp only [paths, *, Paths.pick,reduceCtorEq] at ok
  | _ => cases ok; rfl

end Lorenz.Owner
