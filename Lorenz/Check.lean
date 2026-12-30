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

/-- Keep the cached bound, including storage reuse. Within the flow
budget, also evaluate the bill on the sizes reaching each operation.
A published procedure summary has the same weight for every provider. -/
def Block.portableQuote (p : Block unitSize unitSize) : Usage :=
  let cached := p.portable.quote 0 (p.portable.growAt 0)
  if p.flowWeight ≤ Fact.Analysis.allowance then
    cached.meet (p.localPrice.cost .portable 0 [.unknown]).amortized
  else cached

theorem Block.portable_bound (p : Block unitSize unitSize) (env : Providers) (s : Nat) :
    ((p.link env).run sem () s).2.Le p.portableQuote := by
  have cached := (p.priced env).closed s
  unfold portableQuote
  split
  · have c := (p.localPrice.sound .portable env () s 0 (.atom 0) [.unknown]
      (Nat.le_refl _) ⟨.unknown,List.mem_singleton_self _,trivial⟩).2.1
    apply Usage.le_meet cached
    simpa [PriceMode.target,Covered,Funded,unitSize,Usage.Le,Demand.Le] using c
  · exact cached

/-- Both estimates hold on the original binding. Keep the better bound
for each resource, including reuse proved at a typed loop boundary. -/
def Block.quote (p : Block unitSize unitSize) : Usage :=
  let linked := if p.weight ≤ Static.linkedWeightLimit then (p.localPrice.cost .linked 0 [.unknown]).direct
    else p.plan.atSize p.growth
  linked.meet p.portableQuote

def Block.check (p : Block unitSize unitSize) (b : Budget) : Bool := decide (p.quote.Fits b)

theorem Block.quote_sound (p : Block unitSize unitSize) (s : Nat) :
    (p.code.run sem () s).2.Le p.quote := by
  apply Usage.le_meet
  · split
    · simpa only [PriceMode.target,p.original] using
        (p.localPrice.sound .linked .original () s 0 (.atom 0) [.unknown]
          (Nat.le_refl _) ⟨.unknown,List.mem_singleton_self _,trivial⟩).1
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
