import Lorenz.Timing

namespace Lorenz.Timing.Tests

-- A release can pay for a later request. The original gate still
-- requires two units even if we only want three at the end.
private def free := Demand.ofGate 2 7
example : free.required 3 = 2 := by decide
example : free.required 8 = 3 := by decide
example : Demand.replay [(2,7),(8,0)] 2 = none := by decide
example : Demand.replay [(2,7),(8,0)] 3 = some 0 := by decide

-- The same peak and a smaller return fail the old continuation.
example : (Demand.ofGate 88 70).required 70 = 88 := by decide
example : (Demand.ofGate 88 69).required 70 = 89 := by decide
example : ¬ (Demand.ofGate 88 69).Le (.ofGate 88 70) := by decide

open Clock

-- A fixed release time and a delay do not commute.
private def early := (delay 4).seq (release 10)
private def late := (release 10).seq (delay 4)
example : early.run 0 = 10 ∧ late.run 0 = 14 := by decide
example : early.run 11 = 15 ∧ late.run 11 = 15 := by decide
example : early.latest 9 = none ∧ early.latest 10 = some 6 := by decide
example : late.latest 13 = none ∧ late.latest 14 = some 10 := by decide
example : ∀ s, early.run s ≤ late.run s := (dominates_iff ..).mpr (by decide)

private def line : Line := ⟨8,3,2⟩
private def joined := ((line.fetch 0).both ((delay 3).seq (line.fetch 16))).seq (delay 1)
example : joined.run 0 = 54 ∧ joined.latest 53 = none := by decide
example : joined.run 9 = 63 ∧ joined.latest 63 = some 9 := by decide

end Lorenz.Timing.Tests

def main : IO Unit := IO.println "Checked continuation funding, deadlines and ordered waits"
