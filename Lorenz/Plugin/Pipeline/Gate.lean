import Lorenz.Plugin.Pipeline.Layout
import Lorenz.Plugin.Correct
import Lorenz.Plugin.MemoryMeter

/-! A single length gate protects every intermediate and both prices. -/
namespace Lorenz.Plugin.Pipeline.Prepared
open Wasm (Word)

variable {c : Pipeline} (a : Prepared c)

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
    obtain ⟨work,space⟩ := c.quote_le_capacity a.sized count valid
    have capacity := Nat.lt_of_le_of_lt space a.room
    have priced := prices_ok a.fees (p := p) rfl (p.gateEnv w) (by rwa [lengths])
    rw [lengths] at priced
    obtain ⟨⟨u,hu,vu⟩,v,hv,vv⟩ := priced
    rw [admitted, ite_eq_left valid]
    exact p.gates_quote w (c.quote ns) (by rwa [top,limit])
      ⟨u,hu,vu (Nat.lt_of_le_of_lt work a.clock)⟩
      ⟨v,hv,vv capacity⟩ rfl
  · simp [Plan.gates,top,limit,Nat.lt_of_not_ge valid,admitted,valid]

variable (rs : Stream.Readers) (args : List Word)
  (steps cells frames calls : Word)

theorem gateMeter (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) :
    (Memory.gateMeter a.image.gate (initial rs args steps cells frames calls).env).1 =
      some (c.admitted (sizes rs) (allowance steps cells frames)) := by
  rw [Memory.gateMeter_gates,initial_env]
  exact a.gates _ _ _ _ _ _ len (by simpa using count)

end Lorenz.Plugin.Pipeline.Prepared
