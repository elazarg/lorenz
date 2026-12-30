import Lorenz.Wasm.Ceiling.Certificate
import Lorenz.Residual

/-!
# Reserve a guest quote and charge the measured work

The caller chooses whether to continue after a stop. When it does,
charge the entire prefix, including a last attempted call or trap.
A caller without an exact meter can keep the whole reservation charged.
The balance here is always in guest instructions, separate from source
steps, host work and call credits.
-/
namespace Lorenz.Wasm.Ceiling

variable {bytes : ByteArray} {limit : Nat} {price : Nat → Nat} {p : Entry}

/-- The ordinary demand algebra represents both admission and settlement.
The required balance after seeing the trace is the larger of the initial
quote and the measured debit plus what the continuation needs. -/
theorem Priced.settle (ok : Priced bytes limit price)
    (read : (decode bytes).toOption = some p) (n : Word) (args : List Word)
    (size : n.toNat ≤ limit) (arity : args.length + 1 = p.arity)
    {k : Nat} (path : Prefix p.code (initial (n::args)) k) :
    let hold := price n.toNat
    let debit := Demand.ofGate hold (hold - k)
    debit.net = k ∧
    (∀ reserve, debit.required reserve = max hold (k + reserve)) ∧
    (∀ tail : Demand, (debit.seq tail).Le ((Demand.ofGate hold 0).seq tail)) := by
  have paid := ok.prefix read n args size arity path
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [Demand.ofGate]
    omega
  · intro reserve
    simp only [Demand.required,Demand.seq,Demand.ofGate]
    omega
  · intro tail
    exact Demand.seq_mono (by simp [Demand.Le,Demand.ofGate]; omega) (.refl _)

/-- Funding the price plus a protected balance is sufficient in advance.
At settlement the continuation gets back exactly the unused reservation. -/
theorem Priced.replay (ok : Priced bytes limit price)
    (read : (decode bytes).toOption = some p) (n : Word) (args : List Word)
    (size : n.toNat ≤ limit) (arity : args.length + 1 = p.arity)
    {k : Nat} (path : Prefix p.code (initial (n::args)) k) (reserve : Nat) :
    let hold := price n.toNat
    Demand.replay [(hold,hold - k)] (hold + reserve) = some (reserve + (hold - k)) := by
  have paid := ok.prefix read n args size arity path
  dsimp only
  rw [Demand.replay_iff, Demand.summarize_cons, Demand.summarize_nil,
    Demand.seq_zero (Demand.valid_ofGate ..), (ok.settle read n args size arity path).1]
  simp only [Demand.ofGate]
  omega

end Lorenz.Wasm.Ceiling
