import Lorenz.Plugin.Chain.Entry
import Lorenz.Plugin.Pipeline.Mono

/-!
# Source usage of a two-pass chain

The two dispatches reuse one frame. The input regions and the first
pass's scratch stay live through the second pass. A failed first pass
skips the second pass and leaves the call credit untouched.
-/

namespace Lorenz.Plugin.Chain
open Scalar

variable (c : Chain)

theorem admitted_iff (ns : List Nat) (b : Budget) :
    c.admitted ns b = true ↔ Within ns c.limit c.caps ∧ (c.quote ns).steps ≤ b.steps ∧
      (c.quote ns).cells ≤ b.cells ∧ (c.quote ns).frames ≤ b.frames := by
  unfold admitted
  split
  · rename_i h
    rw [decide_eq_true_eq, and_iff_right h]
  · rename_i h
    exact iff_of_false (by decide) (fun v => h v.1)

variable (rs : Stream.Readers) (args : List Word) (b : Budget) (calls : Nat)

private def borrow (cells : Nat) (body : Usage) : Usage :=
  let take : Usage := ⟨.zero,.ofGate cells 0,.zero⟩
  let give : Usage := ⟨.zero,.ofGate 0 cells,.zero⟩
  take.seq (body.seq give)

private def finishing (flag : Word) (calls : Nat) : Nat :=
  if flag = 0 then 1 else if 0 < calls then 3 else 2

/-- Each invocation pays for dispatch, execution and a validity test.
Only a valid final result attempts to split a credit and possibly publish. -/
def usage : Usage :=
  if c.admitted (sizes rs) b then
    let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
    let held := (sizes rs).sum + a.1.sink.high
    let start := a.2.invoke.seq (.tick 1)
    if a.1.env "$result" = 0 then borrow held start
    else
      let z := c.last.provider.pass (a.1.output.reverse :: rs.drop c.cut) (args.drop c.splitAt)
      let finish := z.2.invoke.seq (.tick (finishing (z.1.env "$result") calls))
      borrow (held + z.1.sink.high) (start.seq finish)
  else .zero

end Lorenz.Plugin.Chain
