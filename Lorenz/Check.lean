import Lorenz.Static
import Lorenz.LocalPrice

/-!
# Static admission

At each sequence and loop boundary, compare the ordinary demand with
the amortized demand after accounting for incoming potential. This lets
a caller combine an inexpensive early edit with linear repeated appends.
-/
namespace Lorenz

namespace Static
open Store

def Block.portableQuote (p : Block unitSize unitSize) : Usage :=
  p.portable.plan.atSize p.portable.growth

theorem Block.portable_bound (p : Block unitSize unitSize) (env : Providers) (s : Nat) :
    ((p.link env).run sem () s).2.Le p.portableQuote :=
  (p.priced env).closed s

/-- Both estimates hold on the original binding. Keep the better bound
for each resource, including reuse proved at a typed loop boundary. -/
def Block.quote (p : Block unitSize unitSize) : Usage :=
  let linked := if p.weight ≤ 65536 then ((LocalPrice.infer p.code).cost 0).direct
    else p.plan.atSize p.growth
  linked.meet p.portableQuote

def Block.check (p : Block unitSize unitSize) (b : Budget) : Bool := decide (p.quote.Fits b)

theorem Block.quote_sound (p : Block unitSize unitSize) (s : Nat) :
    (p.code.run sem () s).2.Le p.quote := by
  apply Usage.le_meet
  · split
    · exact (LocalPrice.sound p.shape () s 0 (Nat.le_refl _) (Nat.le_refl _)).direct
    · rw [p.correctGrowth, p.correctOffer]
      exact (p.amortized_sound s).trans (offer_sound _ _)
  · simpa only [p.original] using p.portable_bound .original s

/-- Both branches were included before the concrete free-cell allowance
selected an execution. Every dynamic gate of that execution is funded. -/
theorem Block.check_sound (p : Block unitSize unitSize) (b : Budget) (ok : p.check b = true) :
    p.code.admit sem () b = some (p.code.run sem () b.cells) := by
  have fits : p.quote.Fits b := of_decide_eq_true ok
  exact (Prog.admit_iff Store.valid _ _ _ _).mpr ⟨rfl, fits.mono (p.quote_sound _)⟩

end Static
end Lorenz
