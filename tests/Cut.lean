import Lorenz.Cut

/-! Two identical payments at distinct positions. A second observer
also sees an intervening allocation, invisible to the ordinary log. -/
namespace Lorenz.CutTest
open Store Static

private def bill : Prog Op (Quota "Calls" × Quota "Calls") Unit :=
  .seq (.first (.call (.prim (.spend "Calls"))))
    (.seq (.first (.seq (.prim (.save 0)) (.prim .release)))
      (.seq .swap (.seq .ununit (.prim (.spend "Calls")))))

private def input := pair (quotaSize "Calls") (quotaSize "Calls")
private def start : Quota "Calls" × Quota "Calls" := (⟨1⟩,⟨1⟩)

private theorem shaped : Shape input unitSize bill :=
  .seq (.first (.call (.prim (.spend "Calls")))) (.seq (.first (.seq (.prim (.save 0))
    (.prim .release))) (.seq .swap (.seq .ununit (.prim (.spend "Calls")))))

private def payment : Event := .quota "Calls" (.spend 1)
private def everyStep : Observer Op Nat := fun _ _ s _ => some s

example : bill.history sem observe start 0 = [payment,payment] := rfl
example : bill.history sem everyStep start 0 = [0,1,0,1] := rfl

-- The first primitive consumes just one of the two live credits.
example : ∃ c : Cut, c.event observe = some payment ∧
    c.owned.units "Calls" + c.frame.units "Calls" = 2 ∧
    c.owned.cells + c.frame.cells + c.free = 2 := by
  obtain ⟨c,ok,idx,seen⟩ := shaped.cutAt start 0 observe (n := 0) (e := payment) rfl
  have replay := (ok.accounts "Calls").replay
  rw [← ok.take observe idx] at replay
  exact ⟨c,seen,(Option.some.inj replay).symm,(ok.cells (by decide)).2⟩

-- Selecting the other copy of the same event gives a different balance.
example : ∃ c : Cut, c.event observe = some payment ∧ c.before observe = [payment] ∧
    c.owned.units "Calls" + c.frame.units "Calls" = 1 := by
  obtain ⟨c,ok,idx,seen⟩ := shaped.cutAt start 0 observe (n := 1) (e := payment) rfl
  have replay := (ok.accounts "Calls").replay
  rw [← ok.take observe idx] at replay
  exact ⟨c,seen,(ok.take observe idx).symm,(Option.some.inj replay).symm⟩

-- Locate the same operation by ordinal among all primitives. Its
-- prefix has three operations yet only one visible movement.
example : ∃ c : Cut, c.event observe = some payment ∧ c.before observe = [payment] ∧
    c.before everyStep = [0,1,0] ∧ c.free = 1 := by
  let last : Occurrence Op := ⟨_,_,.spend "Calls",⟨1⟩,1⟩
  obtain ⟨c,ok,idx,seen⟩ := shaped.cutAt start 0 Occurrence.all (n := 3) (e := last) rfl
  have steps := (ok.take Occurrence.all idx).symm
  have prior : c.prior = (bill.history sem Occurrence.all start 0).take 3 := by
    change c.prior.filterMap some = _ at steps
    simpa using steps
  have eq : c.toOccurrence = last := Option.some.inj seen
  refine ⟨c,?_,?_,?_,?_⟩
  · rw [Cut.event,eq]; rfl
  · rw [Cut.before,prior]; rfl
  · rw [Cut.before,prior]; rfl
  · exact congrArg Occurrence.free eq

end Lorenz.CutTest

def main : IO Unit := IO.println "Checked repeated payments and silent steps at an execution cut."
