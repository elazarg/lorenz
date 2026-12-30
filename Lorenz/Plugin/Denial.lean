import Lorenz.Plugin.Pipeline.Gate
import Lorenz.Plugin.Pipeline.Machine
import Lorenz.Plugin.Pipeline.Certificate

/-! The budget gates run before any body or publication. A denied invocation
pays only for the tests through the first shortfall, including the return.
The bounds apply to the guest even when no input data has been staged. -/

namespace Lorenz.Plugin
open Wasm (Word Env)

/-- Guest instruction ceilings, indexed by the first insufficient resource.
All three entries count operations, including the cells and frames entries. -/
structure DenialOps where
  steps : Nat
  cells : Nat
  frames : Nat
  deriving DecidableEq, Repr

/-- A longest-reader calculation and a four-op length test precede the
shared price calculations. A step denial skips the late assignments.
Each budget adds a three-op test and denial returns with two operations.
The frame test needs no price expression. -/
def Plan.denialOps (p : Plan) (saves : Batches := {}) : DenialOps :=
  let work := p.overhead + 9 + (Saves.cost saves.early).ops + p.steps.cost.ops
  let space := work + 3 + (Saves.cost saves.late).ops + p.cells.cost.ops
  ⟨work, space, space + 3⟩

/-- Choose a ceiling for a denied grant within the supported length range. -/
def DenialOps.forBudget (d : DenialOps) (q grant : Budget) : Nat :=
  if grant.steps < q.steps then d.steps
  else if grant.cells < q.cells then d.cells else d.frames

private theorem denied_gate (p : Plan) (w : Env) (q : Budget)
    {saves : Batches} {u v : Env}
    (size : ((p.gateEnv w) p.top).toNat ≤ p.limit)
    (early : Saves.run (p.gateEnv w) p.arity saves.early = some u)
    (late : Saves.run u (p.arity + saves.early.length) saves.late = some v)
    (steps : ∃ t, p.steps.eval u = some t ∧ t.toNat = q.steps)
    (cells : ∃ t, p.cells.eval v = some t ∧ t.toNat = q.cells)
    (frames : q.frames = 1)
    (denied : decide (q.steps ≤ (w 1).toNat ∧ q.cells ≤ (w 2).toNat ∧ q.frames ≤ (w 3).toNat) = false) :
    let g := Memory.gateMeter p w saves
    g.1 = some false ∧ g.2.ops ≤
      (p.denialOps saves).forBudget q (allowance (w 1) (w 2) (w 3)) := by
  constructor
  · rw [Memory.gateMeter_gates p w saves,
      p.gates_after w q (saves := saves) size early late steps cells frames, denied]
  obtain ⟨a,ha,va⟩ := steps
  obtain ⟨b,hb,vb⟩ := cells
  have hs := (Saves.spent_le (p.gateEnv w) p.arity saves.early).1
  have ht := (p.steps.spent_le u).1
  have hl := (Saves.spent_le u (p.arity + saves.early.length) saves.late).1
  have hc := (p.cells.spent_le v).1
  simp only [Memory.gateMeter, Nat.not_lt.mpr size, ite_false, early, late, ha, hb,
    BitVec.lt_def, va, vb, DenialOps.forBudget, allowance]
  repeat' split
  all_goals
    simp only [*, ite_true, ite_false, Plan.denialOps, appendCost, Memory.ret,
      Memory.inputTest, Memory.priceTest, Memory.wordTest]
    omega

private theorem stopped {r : Option Outcome × Wasm.Cost} {fee : Wasm.Cost} {cap : Nat}
    (cost : fee.ops ≤ cap) (run : r = (some ⟨0,none⟩,fee)) :
    r.1 = some ⟨0,none⟩ ∧ r.2.ops ≤ cap := by
  rw [run]
  exact ⟨rfl,cost⟩

/-- On in-range denial the certified module returns status zero and
spends at most the first failing gate's ceiling. This holds for every
initial memory and access policy, including one forbidding every access. -/
theorem Certificate.denial_ops {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool) (access : Memory.Access)
    (valid : span ns ≤ e.limit) (count : ns.length = e.provider.readers.length)
    (_arity : args.length = e.provider.params.length)
    (denied : e.admitted ns (allowance steps cells frames) = false) :
    let r := Memory.invokeMeter c.plan bytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames calls args host access
    r.1 = some ⟨0,none⟩ ∧ r.2.ops ≤
      c.plan.denialOps.forBudget (e.quote ns) (allowance steps cells frames) := by
  let w := Scalar.values (arguments ns args steps cells frames calls)
  have len : span ns < 2^32 := by
    have h := c.plan.reader_end (r := 0) (by rw [c.readers]; exact e.positive) c.dense
    rw [c.limit] at h
    have := c.address
    omega
  have room : c.plan.readers * c.plan.limit + e.provider.width e.limit ≤ 2^30 := by
    rw [show c.plan.readers * c.plan.limit = c.plan.scratch by rw [Plan.scratch, c.dense]]
    have := c.memory
    omega
  have quote : Prices c.plan e ns (c.plan.gateEnv w) :=
    prices ns args steps cells frames calls len count c.readers c.arity c.regs.1 c.limit
      c.time c.space c.clock room
  rw [Entry.admitted, ite_eq_left valid] at denied
  obtain ⟨stop,cost⟩ := denied_gate c.plan w (e.quote ns)
    (saves := {}) (by rw [quote.size,c.limit]; exact valid)
    rfl rfl (quote.steps valid) (quote.cells valid) rfl denied
  refine stopped cost ?_
  rw [Memory.invokeMeter,c.decoded]
  conv =>
    lhs
    whnf
  simp only [Memory.fromWords, raw_arguments]
  rw [stop]

/-- The shared gate of a certified pipeline rejects before any helper
runs, even with no initialized input or writable scratch in any pass. -/
theorem Pipeline.Certificate.denial_ops {c : Pipeline} {bytes : ByteArray} (a : Pipeline.Certificate c bytes)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool) (access : Pipeline.Watch)
    (valid : span ns ≤ c.limit) (count : ns.length = c.readers)
    (arity : args.length = c.params)
    (denied : c.admitted ns args (allowance steps cells frames) = false) :
    let r := Pipeline.invokeMeter a.image bytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames calls args host access
    r.1 = some ⟨0,none⟩ ∧ r.2.ops ≤
      (a.image.gate.denialOps a.saves).forBudget (c.quote ns args) (allowance steps cells frames) := by
  let p := a.image.gate
  let w := Scalar.values (arguments ns args steps cells frames calls)
  have len := Nat.lt_of_le_of_lt valid a.first_lt
  have top : ((p.gateEnv w) p.top).toNat = span ns := by
    rw [p.gateEnv_top w c.readers_pos,
      show p.lengths w = ns from p.lengths_arguments ns args steps cells frames calls len count]
  obtain ⟨_,_,early,late,work,space⟩ := a.priced ns args steps cells frames calls valid count arity
  rw [Pipeline.admitted, ite_eq_left valid] at denied
  obtain ⟨stop,cost⟩ := denied_gate p w (c.quote ns args) (saves := a.image.saves)
    (by rw [top]; exact valid) early late work space rfl denied
  refine stopped cost ?_
  rw [Pipeline.invokeMeter,a.decoded]
  conv =>
    lhs
    whnf
  simp only [Memory.fromWords, raw_arguments]
  rw [stop]

end Lorenz.Plugin
