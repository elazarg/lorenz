import Lorenz.Static

/-!
# Storage retained across a statement boundary

A public bill can allow a procedure to keep its entire peak. At the
next boundary, the types of the surviving owners may imply a much
smaller net debit. In particular, if no array survives, the only
remaining storage is the fixed footprint of the result. This is
independent of all preceding calls and their private allocations.
-/
namespace Lorenz.Static
open Store

/-- Increase the fixed allowance by at most the difference of the
two layouts. For an array, each unit of growth covers one logical
slot and up to two units of backing capacity plus potential. -/
def Storage.netLimit (before after : Storage) (growth : Nat) : Int :=
  (after.most : Int) - before.least + (if after.arrays then 3 * growth else 0 : Nat)

/-- Tighten the fixed debit. The quote adds the same width charge to
either side of this minimum. -/
def Allowance.atExit (u : Allowance) (before after : Storage) : Allowance :=
  let d := u.plan.cells
  { u with plan := { u.plan with cells :=
    { d with net := min d.net (before.netLimit after u.growth) } } }

variable {a b : Kind} {p : Prog Op a.denote b.denote} {u : Allowance}

theorem PriceBound.atExit (h : PriceBound a.measure b.measure p u)
    (shape : Shape a.measure b.measure p) :
    PriceBound a.measure b.measure p (u.atExit a.storage b.storage) := by
  refine ⟨Int.le_trans (Int.min_le_left ..) h.cells,h.frames,fun x s n room => ?_⟩
  obtain ⟨grow,steps,cells,frames⟩ := h.paid x s n room
  refine ⟨grow,steps,⟨cells.1,?_⟩,frames⟩
  have balance := (shape.balanced x s).1
  have before := (a.storage_bounds x).1
  have after := b.storage_bounds (p.run sem x s).1
  have net := cells.2
  cases eq : b.storage.arrays <;>
    simp only [Allowance.atExit,Allowance.growAt,Allowance.quote,Offer.quote,
      Storage.netLimit,Growth,eq,ite_true,Bool.false_eq_true,ite_false,true_implies]
      at grow after net ⊢ <;> omega

/-- Keep all guarantees at the current entry, including the peak.
Only the credit available to a subsequent command can improve. -/
def Block.atExit (x : Block a.measure b.measure) : Block a.measure b.measure :=
  { x with portable := x.portable.atExit a.storage b.storage
           priced := fun env => (x.priced env).atExit (x.shaped env) }

end Lorenz.Static
