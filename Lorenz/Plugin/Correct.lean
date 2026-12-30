import Lorenz.Plugin.Prepare
import Lorenz.Plugin.Meter
import Lorenz.Plugin.Read

/-!
# What a checked plugin guarantees

Read a supported WebAssembly module as structured instruction sequences.
The longest reader is checked before the two price tests. All three budgets
are checked before a scan. The only call is in the terminal sequence.
The stream's validity flag decides whether the output is eligible for it.
-/
namespace Lorenz.Plugin
open Wasm

def allowance (steps cells frames : Word) : Budget :=
  ⟨steps.toNat,cells.toNat,frames.toNat⟩

def Plan.gates (p : Plan) (w : Env) : Option Bool := do
  let v := p.gateEnv w
  if p.limit < (v p.top).toNat then return false
  let work ← p.steps.eval v
  if (w 1).toNat < work.toNat then return false
  let room ← p.cells.eval v
  if (w 2).toNat < room.toNat then return false
  return decide (0 < (w 3).toNat)

def Plan.finish (p : Plan) (r : State) (calls : Word) (host : List Word → Bool) : Outcome :=
  if r.env p.result = 0 then ⟨1,none⟩
  else if calls.toNat = 0 then ⟨2,none⟩
  else
    let payload := r.output.reverse
    ⟨if host payload then 4 else 3,some payload⟩

def Plan.execute (p : Plan) (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (host : List Word → Bool) : Option Outcome := do
  let s := initial rs args steps cells frames calls
  if ← p.gates s.env then
    let r ← p.body.eval rs s
    return p.finish r calls host
  else return ⟨0,none⟩

namespace Prepared
variable {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)

theorem gates (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length) :
    c.plan.gates (initial rs args steps cells frames calls).env =
      some (e.admitted (sizes rs) (allowance steps cells frames)) := by
  rw [initial_env]
  let w := Scalar.values (arguments (sizes rs) args steps cells frames calls)
  have room : c.plan.scratch + e.provider.width e.limit ≤ 2^30 := by
    have := c.memory
    omega
  have quote : Prices c.plan e (sizes rs) (c.plan.gateEnv w) :=
    prices _ _ _ _ _ _ len (by simpa using count) c.readers c.arity c.regs.1 c.limit
      c.time c.space c.clock room
  change c.plan.gates w = _
  by_cases le : span (sizes rs) ≤ e.limit
  · obtain ⟨u,hu,vu⟩ := quote.steps le
    obtain ⟨v,hv,vv⟩ := quote.cells le
    have cost : w 1 = steps := rfl
    have space : w 2 = cells := rfl
    have depth : w 3 = frames := rfl
    simp only [Plan.gates,quote.size,c.limit,Nat.not_lt.mpr le,ite_false,hu,hv,bind,
      Option.bind_some,cost,space,depth,vu,vv,Entry.quote,pure]
    split <;> (try split) <;>
      simp only [Option.some.injEq] <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Entry.admitted_iff, allowance, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> omega
  · simp [Plan.gates,quote.size,c.limit,Nat.lt_of_not_ge le,Entry.admitted,le]

theorem pass (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) :
    ∃ r, c.plan.body.eval rs (initial rs args steps cells frames calls) = some r ∧
      r.output.reverse = (e.provider.run rs args).1 ∧
      r.env c.plan.result = (e.provider.run rs args).2 ∧
      r.sink = (e.provider.pass rs args).1.sink ∧
      r.sink.high ≤ e.provider.width (span (sizes rs)) := by
  obtain ⟨_,lowered,sound⟩ := c.code
  rw [sound]
  obtain ⟨r,hr,⟨out,vars,_⟩,_⟩ := lower_sound lowered (slot_inj _) rs _
    (e.provider.start rs args)
    ⟨rfl,initial_ok _ rs args steps cells frames calls count arity c.distinct e.positive,rfl⟩ 0 rfl
  refine ⟨r,hr,congrArg (fun s : Stream.Sink => s.data.reverse) out,vars _ _ c.result,out,?_⟩
  rw [out]
  exact (e.pass_bounded rs args).2

theorem correct (host : List Word → Bool) (len : span (sizes rs) < 2^32)
    (count : rs.length = e.provider.readers.length) (arity : args.length = e.provider.params.length) :
    c.plan.execute rs args steps cells frames calls host =
      some (e.run rs args (allowance steps cells frames) calls.toNat host) := by
  simp only [Plan.execute, c.gates rs args steps cells frames calls len count,
    bind, Option.bind_some, Entry.run]
  split
  · obtain ⟨r,hr,out,flag,_⟩ := c.pass rs args steps cells frames calls count arity
    simp only [hr,Option.bind_some,pure,Plan.finish,out,flag,settle_eq]
    by_cases empty : calls.toNat = 0
    · simp [empty]
    · simp [empty,Nat.pos_of_ne_zero empty]
  · rfl

end Prepared
end Lorenz.Plugin
