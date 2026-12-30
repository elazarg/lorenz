import Lorenz.Owner.Paths
import Lorenz.Owner.Report
import Lorenz.Stream.Measured.Same

/-!
# Remove repeated tests from symbolic paths

A path describes one observation, so a retry sees the same result of a
comparison on the same registers. Only remember comparisons whose two
sides fit in words. Distinct tests, including checks after a refund,
continue to branch.
-/
namespace Lorenz.Owner.Paths
open Scalar Stream.Measured

private abbrev Facts := Expr → Option Bool

private def learn (k : Facts) (e : Expr) (b : Bool) : Facts :=
  fun t => if sameArgs [e] [t] then some b else k t

private def Holds (v : Env) (k : Facts) := ∀ e b, k e = some b → (e.eval v != 0) = b

private theorem Holds.learned {v : Env} {k : Facts} (valid : Holds v k) {e : Expr} {b : Bool}
    (h : (e.eval v != 0) = b) : Holds v (learn k e b) := by
  intro t r hit
  unfold learn at hit
  split at hit
  · rename_i same
    have eq := (List.cons.inj (sameArgs_eq same)).1
    cases hit
    exact eq ▸ h
  · exact valid t r hit

private def pruneWith (k : Facts) : Paths → Paths
  | .fork x y yes no =>
    if x.safe && y.safe then
      let e := cmp x y
      match k e with
      | some true => pruneWith k yes
      | some false => pruneWith k no
      | none => .fork x y (pruneWith (learn k e true) yes) (pruneWith (learn k e false) no)
    else .fork x y yes no
  | .observe q p => .observe q (pruneWith k p)
  | .measure q p => .measure q (pruneWith k p)
  | p => p

private theorem pruneWith_ok (v : Env) (xs : List Word) (μ : Rewrite) (p : Paths)
    {k : Facts} (valid : Holds v k) : (pruneWith k p).pick v xs μ = p.pick v xs μ := by
  induction p generalizing k with
  | done | unsupported => rfl
  | observe q p ih | measure q p ih => simp only [pruneWith,pick,ih valid]
  | fork x y yes no hy hn =>
    rw [pruneWith]
    split
    · rename_i safe
      obtain ⟨sx,sy⟩ := Bool.and_eq_true_iff.mp safe
      have eq := cmp_ok sx sy v
      dsimp only
      split
      · rename_i h
        rw [hy valid,pick,ite_eq_left (eq.mp (valid _ _ h))]
      · rename_i h
        rw [hn valid,pick,ite_eq_right (fun yes => Bool.false_ne_true ((valid _ _ h).symm.trans (eq.mpr yes)))]
      · simp only [pick]
        split
        · rename_i yes
          exact hy (valid.learned (eq.mpr yes))
        · rename_i no
          exact hn (valid.learned (Bool.eq_false_iff.mpr (fun x => no (eq.mp x))))
    · rfl

def prune (p : Paths) := pruneWith (fun _ => none) p

theorem pick_prune (v : Env) (xs : List Word) (μ : Rewrite) (p : Paths) :
    p.prune.pick v xs μ = p.pick v xs μ :=
  pruneWith_ok _ _ _ _ (fun _ _ h => nomatch h)

end Lorenz.Owner.Paths
