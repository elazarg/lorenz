import Lorenz.Plugin.Lookup.Entry

/-! The lookup runs between passes, after validation. Its step charge
uses the same narrowed handoff width as the credit and guest ceilings. -/
namespace Lorenz.Plugin.Lookup
open Scalar

/-- A smaller request can contain fewer complete records than the
deployed guest accepts. Specialize the ceiling without changing its code. -/
def Spec.atWidth (spec : Spec) (width : Nat) : Spec :=
  { spec with limit := min spec.limit (width / spec.stride)
              bounded := Nat.le_trans (Nat.min_le_left ..) spec.bounded }

def Spec.forRequest (spec : Spec) (c : Pipeline) (ns : List Nat) (priced : List Word) :=
  spec.atWidth (c.first.handoffWidth (ns.take c.cut) priced)

/-- One shape check followed by a split, read, call and store per record. -/
def Spec.cost (s : Spec) : HandoffCost :=
  ⟨1,4,s.limit,s.stride,s.positive,s.fits⟩

theorem Spec.cost_eval (s : Spec) (width : Nat) :
    s.cost.eval width = (s.atWidth width).reserve := rfl

/-- Only publication retries add a constant to the first pass. -/
def price (s : Spec) (ports : Ports) (source : Pipeline) : Pipeline :=
  Delivery.raisePipeline ports.reserve (match source with
    | .last e => .last e
    | .more e t => .more {e with transfer := some s.cost} t)

theorem quote_price (s : Spec) (ports : Ports) (e : Entry) (t : Pipeline)
    (ns : List Nat) (args : List Word) (free : e.transfer = none) :
    let c := Pipeline.more e t
    let q := c.quote ns args
    (price s ports c).quote ns args =
      {q with steps := q.steps + (s.forRequest c ns args).reserve + ports.reserve} := by
  simp only [price,Delivery.quote_pipeline]
  simp only [Pipeline.quote,Pipeline.amounts,Pipeline.stages,
    Spec.forRequest,Pipeline.cut,Pipeline.first,Entry.transferSteps,free,Option.map_none,
    Option.map_some,Option.getD_none,Option.getD_some,Spec.cost_eval,Nat.add_zero]
  rw [Nat.add_right_comm _ (s.atWidth _).reserve]
  rfl

/-- A caller that budgets every declared record still passes admission. -/
theorem admits_reserved (s : Spec) (ports : Ports) (e : Entry) (t : Pipeline)
    (ns : List Nat) (args : List Word) (b : Budget) (free : e.transfer = none)
    (funded : (Delivery.raisePipeline (s.reserve + ports.reserve) (.more e t)).admitted
      ns args b = true) : (price s ports (.more e t)).admitted ns args b = true := by
  obtain ⟨before,time⟩ := (Delivery.admitted_pipeline ..).mp funded
  obtain ⟨valid,_,space,frames⟩ := (Pipeline.admitted_iff ..).mp before
  rw [Pipeline.admitted_iff,quote_price s ports e t ns args free]
  have le : (s.forRequest (.more e t) ns args).reserve ≤ s.reserve :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.min_le_left ..)) 1
  exact ⟨valid,Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left le _) _)
    (by rwa [Nat.add_assoc]),space,frames⟩

end Lorenz.Plugin.Lookup
