import Lorenz.Plugin.Pipeline.Usage
import Lorenz.Plugin.Chain.Usage

/-! The two-stage specialization preserves admission, settlement and
realized source usage for every budget and host response. -/
namespace Lorenz.Plugin.Pipeline
open Scalar

variable (c : Chain) (rs : Stream.Readers) (args : List Word) (b : Budget) (calls : Nat)
  (host : List Word → Bool)

theorem quote_two (ns : List Nat) (args : List Word) :
    (more c.first (.last c.last)).quote ns args = c.quote ns := by
  simp [quote,amounts,stages,Scratch.two,Entry.handoffWidth,c.plain,c.terminal,
    Entry.transferSteps,c.direct.1,Chain.quote,Chain.cut,Nat.add_assoc]
  omega

theorem admitted_two (ns : List Nat) (args : List Word) (b : Budget) :
    (more c.first (.last c.last)).admitted ns args b = c.admitted ns b := by
  rw [admitted,quote_two]
  rfl

theorem run_two :
    (more c.first (.last c.last)).run rs args b calls host = c.run rs args b calls host := by
  rw [run,publication,admitted_two,Chain.run_publication]
  rfl

private theorem fees (flag : Word) (credits : Nat) :
    1 + (if flag != 0 then (if 0 < credits then 2 else 1) else 0) =
    (if flag = 0 then 1 else if 0 < credits then 3 else 2) := by
  by_cases h : flag = 0#32 <;> simp [h] <;> split <;> rfl

theorem usage_two :
    (more c.first (.last c.last)).usage rs args b calls = c.usage rs args b calls := by
  simp only [usage,Chain.usage,admitted_two,passes,Chain.cut,Chain.splitAt]
  split
  · split
    · rw [Usage.seq_assoc,Usage.tick_seq]
      rfl
    · simp only [Scratch.two,Nat.add_assoc,Usage.seq_assoc,Usage.tick_seq]
      -- The two implementations group the final test with different fees.
      congr 6
      exact fees _ _
  · rfl

end Lorenz.Plugin.Pipeline

namespace Lorenz.Plugin.Chain
open Scalar

variable (c : Chain) (rs : Stream.Readers) (args : List Word) (b : Budget)
  (calls : Nat) (host : List Word → Bool)

theorem cells_eq (gate : c.admitted (sizes rs) b = true) :
    let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
    let held := (sizes rs).sum + a.1.sink.high
    let n := if a.1.env "$result" = 0 then held else
      held + (c.last.provider.pass (a.1.output.reverse :: rs.drop c.cut)
        (args.drop c.splitAt)).1.sink.high
    (c.usage rs args b calls).cells = .ofGate n n := by
  rw [← Pipeline.usage_two,Pipeline.cells_eq _ _ _ _ _ (by rwa [Pipeline.admitted_two])]
  simp only [Pipeline.passes,cut,splitAt,Nat.add_assoc]
  split <;> simp only [Pipeline.Scratch.two] <;> rfl

theorem conservation :
    let r := c.run rs args b calls host
    (⟨calls⟩ : Store.Quota "Calls").split r.spent =
      .inl (⟨r.remaining calls⟩, ⟨r.spent⟩) ∧ r.remaining calls + r.spent = calls := by
  rw [← Pipeline.run_two]
  exact Pipeline.conservation ..

end Lorenz.Plugin.Chain
