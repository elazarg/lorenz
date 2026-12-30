import Proofs.BookingSource
import Lorenz.Plugin.Fit

/-!
# A concrete lower bound on the separate pass

Twenty-four independent bins have no available stock. The list of
holds is empty. Every bin contributes a pair to the offered report.
The cost below counts the stream body alone. A client quote also
includes four steps outside that body.
-/
namespace Lorenz.Library.Booking.Refusals
open Lorenz.Stream Plugin

def stock : Readers := [(List.replicate 24 [1,0,0]).flatten,[]]

theorem used : (separate.provider.pass stock [1]).2.steps.peak = 1700 := by
  unfold Func.pass Func.start
  rw [separate_eq.1,separate_eq.2.1,separate_eq.2.2]
  kernel_rfl

/-- Regardless of how the compiler discovers a price, any sound plan
for the unmodified body must pay at least this much on this shape. -/
theorem floor (q : Fit.Proofs separate.provider) :
    1700 ≤ q.install.costAt [72,0] := by
  have bound := (q.install.pass_priced stock [1]).1.1.1
  rw [q.pass,used] at bound
  exact bound

/-- These are the pass budgets offered by clients 3, 7 and 8 at this
length. Even the largest one cannot cover the measured execution. -/
theorem short (q : Fit.Proofs separate.provider) :
    66 * 24 + 64 < q.install.costAt [72,0] ∧
    64 * 24 + 32 < q.install.costAt [72,0] ∧
    68 * 24 + 64 < q.install.costAt [72,0] := by
  have := floor q
  omega

end Lorenz.Library.Booking.Refusals
