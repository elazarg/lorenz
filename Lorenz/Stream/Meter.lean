import Lorenz.Stream.Index
import Lorenz.Loan.ProgramMeter

/-! The same metered pass is used for planning and writing. -/
namespace Lorenz.Stream
open Scalar

private def rate : ProgramMeter.Rate Op
  | _, _, .call rs c => c.cost rs
  | _, _, .step a => a.cost
  | _, _, .test _ g => g.cost

private theorem rate_exact : ProgramMeter.Exact sem rate := by
  intro A B op a s
  cases op <;> rfl

private abbrev Checked (p : Prog Op Frame Frame) := ProgramMeter.Metered rate_exact p

private def guarded {p : Prog Op Frame Frame} :
    (exits : Bool) → Checked p → Checked (guardRunning exits p)
  | false, x => x
  | true, x =>
    ⟨fun f k fuel => if f.stopped then some (f, .zero) else x.exec f k fuel, by
      intro f k fuel
      rw [guardRunning_run, Bool.true_and]
      split
      · simp [Meter.cap, Usage.zero, Demand.zero]
      · exact x.spec f k fuel⟩

private def visits {p : Prog Op Frame Frame} (exits : Bool) (n : Nat) (x : Checked p) :
    Checked (.loop n (guardRunning exits p)) :=
  (guarded exits x).loop n (fun f => !(exits && f.stopped)) (by
    intro f idle k
    have stop : (exits && f.stopped) = true := by simpa using idle
    rw [guardRunning_run, ite_eq_left stop])

/-- Test fuel before evaluating the condition or forcing a table. -/
private def test {rs : Readers} (cache : Index rs) (g : Test) :
    ProgramMeter.Metered rate_exact (.prim (.test rs g)) where
  exec f _ fuel := if g.cost ≤ fuel then some (cache.choose g f, Usage.tick g.cost) else none
  spec f _ fuel := by
    rw [Index.choose_eq]
    rfl

/-- Price a call once per site, then check the full published charge
before preparing the provider or evaluating any of its arguments. -/
private def call {rs : Readers} (cache : Index rs) (c : ReadCall) :
    Checked (.prim (.call rs c)) :=
  let cost := c.cost rs
  let invoke := cache.call c
  ⟨fun f _ fuel => if cost ≤ fuel then some (invoke.get.apply f, Usage.tick cost) else none, by
    intro f _ fuel
    rw [Index.call_eq]
    rfl⟩

/-- Install the early exit at the source scan, where we know which
breaks it handles. The ordinary primitive meter checks each expression
before evaluating it. -/
private def compile (rs : Readers) (cache : Index rs) : (b : Block) → Checked (b.code rs)
  | .skip => .standard rate_exact .skip
  | .call c => call cache c
  | .step a => .standard rate_exact (.prim (.step a))
  | .seq a b => (compile rs cache a).seq (guarded a.exits (compile rs cache b))
  | .branch g y n =>
    (test cache g).seq
      ((compile rs cache y).branch (compile rs cache n))
  | .scan s b =>
    let enter := ProgramMeter.Metered.standard rate_exact (.prim (.step (.enter (s.inputs rs))))
    let advance := ProgramMeter.Metered.standard rate_exact (.prim (.step (.advance s)))
    let leave := ProgramMeter.Metered.standard rate_exact (.prim (.step .leave))
    enter.seq ((visits b.exits (s.visits rs) (advance.seq (compile rs cache b))).seq leave)

def Func.fitsSteps (f : Func) (rs : Readers) (args : List Word) (fuel : Nat) : Bool :=
  ((compile rs (cached rs) f.body).exec (f.start rs args) 0 fuel).isSome

theorem Func.fitsSteps_iff (f : Func) (rs args fuel) :
    f.fitsSteps rs args fuel = true ↔ (f.pass rs args).2.steps.peak ≤ fuel :=
  (compile rs (cached rs) f.body).fits (f.start rs args) 0 fuel

end Lorenz.Stream
