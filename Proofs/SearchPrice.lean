import Lorenz.Loan.Fixed
import Proofs.Search

/-! Actual step receipts of the five public search functions. -/
namespace Lorenz.Library.Search
open Loan Scalar

def functions : List Func := [api.bisectLeft, api.bisectRight, api.closedIntervalCount,
  api.containsKey, api.hasExactly]

private def targetOnly : Input → Option Nat
  | .target => none
  | .reader _ => some 0

private theorem sizes (f : Func) (xs args : List Word) (src : Input) :
    (f.initial xs [] args).size src = (targetOnly src).getD xs.length := by
  cases src with
  | target => rfl
  | reader i => simp [Func.initial, Scope.start, State.size, targetOnly, List.getD]; rfl

private def exactLog (f : Func) : Bool :=
  f.body.fixedCost false && decide (f.body.boundFor targetOnly = f.quote.bill) &&
    decide (f.quote.bill.growth = .term 0 1)

/-- Check the expanded code and its agreement with each published bill. -/
private theorem checked : functions.all exactLog = true := by kernel_rfl

private theorem measured (f : Func) (ok : exactLog f = true) (xs args : List Word) :
    (f.execute xs [] args).2 = Usage.tick (f.cost xs.length) := by
  simp only [exactLog, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [f.execute_fixed ok.1.1 xs [] args xs.length targetOnly (sizes f xs args), ok.1.2]
  rfl

/-- Exact execution counts before dispatch by a caller. All five
functions have one array input. Size is its initialized length. -/
theorem execute_prices (xs args : List Word) :
    let n := xs.length
    (api.bisectLeft.execute xs [] args).2 = Usage.tick (4 * bits n + 6) ∧
    (api.bisectRight.execute xs [] args).2 = Usage.tick (4 * bits n + 6) ∧
    (api.closedIntervalCount.execute xs [] args).2 = Usage.tick (8 * bits n + 29) ∧
    (api.containsKey.execute xs [] args).2 = Usage.tick (8 * bits n + 24) ∧
    (api.hasExactly.execute xs [] args).2 = Usage.tick (8 * bits n + 38) := by
  have proof := checked
  simp only [functions, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at proof
  obtain ⟨a,b,c,d,e⟩ := proof
  obtain ⟨ha,hb,hc,hd,he⟩ := prices xs.length
  rw [measured _ a, measured _ b, measured _ c, measured _ d, measured _ e]
  simp only [ha, hb, hc, hd, he, and_self]

/-- Explicit constants for the first bisection on every nonempty array. -/
theorem bisect_left_bounds (xs : List Word) (key : Word) (positive : 0 < xs.length) :
    let steps := (api.bisectLeft.execute xs [] [key]).2.steps.peak
    4 * bits xs.length ≤ steps ∧ steps ≤ 10 * bits xs.length := by
  rw [(execute_prices xs [key]).1]
  simp only [Usage.tick, Demand.ofGate, bits, ite_eq_right (Nat.ne_of_gt positive)]
  omega

/-- All five measured step functions are Θ(bits(n)). The input may be
unsorted and the position may saturate. Neither changes the charge. -/
theorem logarithmic {f : Func} (member : f ∈ functions) :
    ∃ C N : Nat, 0 < C ∧ ∀ xs args, N ≤ xs.length →
      let steps := (f.execute xs [] args).2.steps.peak
      bits xs.length ≤ C * steps ∧ steps ≤ C * bits xs.length := by
  have ok := List.all_eq_true.mp checked f member
  simp only [exactLog, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨C,N,pos,bound⟩ := f.execute_growth ok.1.1 targetOnly
  refine ⟨C,N,pos,?_⟩
  intro xs args large
  simpa only [ok.1.2, ok.2, Growth.eval, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
    using bound xs [] args xs.length large (sizes f xs args)

end Lorenz.Library.Search
