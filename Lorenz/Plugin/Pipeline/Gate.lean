import Lorenz.Plugin.Pipeline.Layout
import Lorenz.Plugin.Correct
import Lorenz.Plugin.MemoryMeter

/-! A single length gate protects every intermediate and both prices. -/
namespace Lorenz.Plugin.Pipeline.Prepared
open Wasm (Word)

variable {c : Pipeline} (a : Prepared c)

/-- The same price expressions decide admission and justify the
shorter charge on a denied request. Both use the actual word locals. -/
theorem priced (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (valid : Within ns c.limit c.caps) (count : ns.length = c.readers) (arity : args.length = c.params) :
    let p := a.image.gate
    let w := Scalar.values (arguments ns args steps cells frames calls)
    let q := c.quote ns args
    ∃ u v, Saves.run (p.gateEnv w) p.arity a.saves.early = some u ∧
      Saves.run u (p.arity + a.saves.early.length) a.saves.late = some v ∧
      (∃ t, p.steps.eval u = some t ∧ t.toNat = q.steps) ∧
      (∃ t, p.cells.eval v = some t ∧ t.toNat = q.cells) := by
  let p := a.image.gate
  let w := Scalar.values (arguments ns args steps cells frames calls)
  have len := Nat.lt_of_le_of_lt valid.1 a.first_lt
  have locals : c.arity ≤ p.slots := Nat.le_add_right ..
  have lengths : p.lengths (p.gateEnv w) = ns := by
    rw [p.lengths_gateEnv w (Nat.le_trans (Nat.le_add_right ..) locals)]
    exact p.lengths_arguments ns args steps cells frames calls len count
  obtain ⟨work,space⟩ := c.quote_le_capacity args a.sized count valid
  have capacity := Nat.lt_of_le_of_lt space a.room
  have words (i : Nat) (hi : i < c.params) :
      p.gateEnv w (4 + c.readers + i) = args[i]?.getD 0 := by
    have slot : 4 + c.readers + i < p.slots :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (4 + c.readers)) locals
    rw [p.gateEnv_local w slot,← count]
    exact wordArgument ns args steps cells frames calls (by rw [count]; exact c.readers_pos) i
  have priced := prices_ok a.fees (p := p) rfl (p.gateEnv w) arity words a.sized
    (by rwa [lengths]) a.room
  rw [lengths] at priced
  obtain ⟨v,saved,⟨t,ht,vt⟩,r,hr,vr⟩ := priced
  rw [Batches.all,Saves.append,Option.bind_eq_some_iff] at saved
  obtain ⟨u,early,late⟩ := saved
  have stable : a.steps.eval v = a.steps.eval u := by
    rcases a.early with empty | safe
    · rw [empty,Saves.run,Option.some.injEq] at late
      rw [late]
    · exact Memory.eval_eq safe fun i hi => Saves.earlier late hi
  rw [stable] at ht
  exact ⟨u,v,early,late,⟨t,ht,vt (Nat.lt_of_le_of_lt work a.clock)⟩,r,hr,vr capacity⟩

theorem accepts_iff (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = c.readers) :
    a.image.gate.accepts (Scalar.values (arguments ns args steps cells frames calls)) ↔
      Within ns c.limit c.caps := by
  let p := a.image.gate
  let w := Scalar.values (arguments ns args steps cells frames calls)
  have eq : p.lengths w = ns := p.lengths_arguments ns args steps cells frames calls len count
  change p.accepts w ↔ _
  rw [Plan.accepts,p.gateEnv_top w c.readers_pos,eq]
  rfl

theorem gates (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = c.readers)
    (arity : args.length = c.params) :
    a.image.gate.gates (Scalar.values (arguments ns args steps cells frames calls)) a.saves =
      some (c.admitted ns args (allowance steps cells frames)) := by
  let p := a.image.gate
  let w := Scalar.values (arguments ns args steps cells frames calls)
  change p.gates w a.saves = _
  have gate := a.accepts_iff ns args steps cells frames calls len count
  by_cases valid : Within ns c.limit c.caps
  · obtain ⟨_,_,early,late,time,space⟩ := a.priced ns args steps cells frames calls valid count arity
    rw [admitted, ite_eq_left valid]
    exact p.gates_after w (c.quote ns args) (gate.mpr valid) early late time space rfl
  · have fail : ¬ p.accepts w := mt gate.mp valid
    rw [admitted,ite_eq_right valid]
    simp only [Plan.gates,ite_eq_left fail,pure]

variable (rs : Stream.Readers) (args : List Word)
  (steps cells frames calls : Word)

theorem gateMeter (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
    (arity : args.length = c.params) :
    (Memory.gateMeter a.image.gate (initial rs args steps cells frames calls).env a.image.saves).1 =
      some (c.admitted (sizes rs) args (allowance steps cells frames)) := by
  rw [Memory.gateMeter_gates _ _ a.image.saves,initial_env]
  exact a.gates _ _ _ _ _ _ len (by simpa using count) arity

end Lorenz.Plugin.Pipeline.Prepared
