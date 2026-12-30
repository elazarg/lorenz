import Lorenz.Plugin.Chain.Layout
import Lorenz.Plugin.Correct

/-! A single length gate protects the intermediate and both price expressions. -/
namespace Lorenz.Plugin.Chain.Prepared
open Wasm (Word)

variable {c : Chain} (a : Prepared c)

theorem gates (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = c.readers) :
    a.image.gate.gates (Scalar.values (arguments ns args steps cells frames calls)) =
      some (c.admitted ns (allowance steps cells frames)) := by
  let p := a.image.gate
  let w := Scalar.values (arguments ns args steps cells frames calls)
  change p.gates w = _
  have top : ((p.gateEnv w) p.top).toNat = span ns := by
    rw [p.gateEnv_top w c.readers_pos,
      show p.lengths w = ns from p.lengths_arguments ns args steps cells frames calls len count]
  have limit : p.limit = c.limit := rfl
  by_cases valid : span ns ≤ c.limit
  · have lengths : p.lengths (p.gateEnv w) = ns := by
      rw [p.lengths_gateEnv w (show 4 + c.readers ≤ c.arity from Nat.le_add_right ..)]
      exact p.lengths_arguments ns args steps cells frames calls len count
    have fit : c.first.provider.widthAt ((p.lengths (p.gateEnv w)).take c.cut) < 2^32 := by
      rw [lengths]
      exact Nat.lt_of_le_of_lt (c.middle_le valid) (Nat.lt_trans a.limit_lt (by decide))
    have priced := prices_ok a.fees (p := p) rfl (p.gateEnv w) fit
    rw [lengths] at priced
    obtain ⟨⟨u,hu,vu⟩,v,hv,vv⟩ := priced
    obtain ⟨work,space⟩ := c.quote_le_capacity count valid
    have capacity : c.capacity < 2^32 := by
      have := a.memory
      omega
    rw [admitted, ite_eq_left valid]
    exact p.gates_quote w (c.quote ns) (by rwa [top,limit])
      ⟨u,hu,vu (Nat.lt_of_le_of_lt work a.clock)⟩
      ⟨v,hv,vv (Nat.lt_of_le_of_lt space capacity)⟩ rfl
  · simp [Plan.gates,top,limit,Nat.lt_of_not_ge valid,admitted,valid]

end Lorenz.Plugin.Chain.Prepared
