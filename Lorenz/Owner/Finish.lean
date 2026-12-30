import Lorenz.Owner.Prune
import Lorenz.Owner.Simulate
import Lorenz.Owner

/-!
# Close the paths and apply the source gate

Every reachable leaf must return one owner, optionally tagged.
The initial charge is included once. Branch comparisons and the wire fields must
all lower to unsigned words with no loss of precision.
-/
namespace Lorenz.Owner
open Scalar

private def finish (n : Quantity) (u : Charges) : Symbol → Option Script
  | .pair (.pair (.atom s) (.words rs)) (.atom (.lit 0)) => record n s rs .plain u
  | .pair (.inl (.pair (.atom s) (.words rs))) (.atom (.lit 0)) => record n s rs .left u
  | .pair (.inr (.pair (.atom s) (.words rs))) (.atom (.lit 0)) => record n s rs .right u
  | _ => none

def Paths.lower (n : Quantity) (prior : Charges) : Paths → Option Script
  | .done out u => finish n (prior.seq u) out
  | .observe .. | .measure .. | .unsupported => none
  | .fork x y yes no => do
    if !(x.safe && y.safe) then none else
      return .branch (cmp x y) (← lower n prior yes) (← lower n prior no)

def result (b : Budget) (before : Usage) (r : Observation) : Option Observation :=
  let total := before.seq r.2
  if total.Fits b then some (r.1,total) else none

variable {xs : List Word} {v : Env} {n : Quantity} (len : n.eval v = xs.length)
include len

private theorem finish_ok (u : Charges) (out : Symbol) {p : Script}
    (ok : finish n u out = some p) :
    Reports xs (p.eval v) (if (u.eval v).Fits (grant v) then
      some (out.eval xs v, u.eval v) else none) := by
  unfold finish at ok
  split at ok
  · exact record_ok len _ _ .plain u ok
  · exact record_ok len _ _ .left u ok
  · exact record_ok len _ _ .right u ok
  · contradiction

theorem Paths.lower_ok (paths : Paths) (prior : Charges) {p : Script}
    (ok : paths.lower n prior = some p) :
    ∃ r, paths.pick v xs .keep = some r ∧
      Reports xs (p.eval v) (result (grant v) (prior.eval v) (r.eval xs v .keep)) := by
  induction paths generalizing p with
  | done out u =>
    have obs := finish_ok len (prior.seq u) out ok
    rw [Charges.eval_seq] at obs
    exact ⟨⟨out,u⟩,rfl,obs⟩
  | observe | measure | unsupported => contradiction
  | fork x y yes no hy hn =>
    rw [lower] at ok
    split at ok
    · contradiction
    rename_i h
    simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true] at h
    simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨a,ha,b,hb,rfl⟩ := ok
    simp only [Script.eval,cmp_ok h.1 h.2,pick]
    by_cases test : x.eval v ≤ y.eval v
    · simpa only [test,ite_true] using hy ha
    · simpa only [test,ite_false] using hn hb

def available (prior : Charges) : Space :=
  (Space.start (.read (.var "$space"))).after prior.cells

omit len in
theorem available_eval (prior : Charges) (env : Env) :
    (available prior).eval env = ((prior.eval env).remaining (grant env)).cells := by
  rw [available,Space.eval_after,Space.eval_start]
  rfl

def Plan.compile (p : Plan) (n : Quantity) (a : Symbol) (prior : Charges) : Option Script :=
  (p.paths n a (available prior)).prune.lower n prior

theorem Plan.compile_ok (p : Plan) (a : Symbol) (prior : Charges) {script : Script}
    (ok : p.compile n a prior = some script) :
    ∃ r, p.eval (a.eval xs v) ((prior.eval v).remaining (grant v)).cells = some r ∧
      Reports xs (script.eval v) (result (grant v) (prior.eval v) r) := by
  unfold compile at ok
  obtain ⟨r,h,obs⟩ := Paths.lower_ok len _ _ ok
  rw [Paths.pick_prune] at h
  have step := Plan.paths_ok len p a _ h
  rw [available_eval] at step
  exact ⟨_,step,obs⟩

end Lorenz.Owner
