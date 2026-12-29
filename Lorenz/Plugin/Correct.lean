import Lorenz.Plugin.Prepare
import Lorenz.Plugin.Meter
import Lorenz.Plugin.Read

/-!
# What a checked plugin guarantees

Read a supported WebAssembly module as structured instruction sequences.
The length gate precedes the two price tests. All three budgets
are checked before a scan. The only call is in the terminal sequence.
The stream's validity flag decides whether the output is eligible for it.
-/
namespace Lorenz.Plugin
open Wasm

def allowance (steps cells frames : Word) : Budget :=
  ⟨steps.toNat,cells.toNat,frames.toNat⟩

def Plan.gates (p : Plan) (w : Env) : Option Bool := do
  if p.limit < (w 0).toNat then return false
  let work ← p.steps.eval w
  if (w 1).toNat < work.toNat then return false
  let room ← p.cells.eval w
  if (w 2).toNat < room.toNat then return false
  return decide (0 < (w 3).toNat)

def Plan.finish (p : Plan) (r : State) (calls : Word) (host : List Word → Bool) : Outcome :=
  if r.env p.result = 0 then ⟨1,none⟩
  else if calls.toNat = 0 then ⟨2,none⟩
  else
    let payload := r.output.reverse
    ⟨if host payload then 4 else 3,some payload⟩

def Plan.execute (p : Plan) (xs args : List Word) (steps cells frames calls : Word)
    (host : List Word → Bool) : Option Outcome := do
  let s := initial xs args steps cells frames calls
  if ← p.gates s.env then
    let r ← p.body.eval xs s
    return p.finish r calls host
  else return ⟨0,none⟩

namespace Prepared
variable {e : Entry} (c : Prepared e) (xs args : List Word) (steps cells frames calls : Word)

theorem gates (len : xs.length < 2^32) :
    c.plan.gates (initial xs args steps cells frames calls).env =
      some (e.admitted xs.length (allowance steps cells frames)) := by
  rw [initial_env]
  let w := Scalar.values ([BitVec.ofNat 32 xs.length,steps,cells,frames,calls] ++ args)
  have input : w 0 = BitVec.ofNat 32 xs.length := rfl
  have size : (w 0).toNat = xs.length := by
    rw [input,BitVec.toNat_ofNat,Nat.mod_eq_of_lt len]
  change c.plan.gates w = _
  by_cases le : xs.length ≤ e.limit
  · have small : e.room.eval e.limit < 2^32 := by
      have := c.memory
      omega
    obtain ⟨u,hu,vu⟩ := price_sound c.time w size c.clock le
    obtain ⟨v,hv,vv⟩ := price_sound c.space w size small le
    have cost : w 1 = steps := rfl
    have space : w 2 = cells := rfl
    have depth : w 3 = frames := rfl
    simp only [Plan.gates,size,c.limit,Nat.not_lt.mpr le,ite_false,hu,hv,bind,
      Option.bind_some, cost,space,depth,vu,vv,Entry.work_eval,Entry.room_eval,
      pure]
    split <;> (try split) <;>
      simp only [Option.some.injEq] <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Entry.admitted_iff, allowance, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> omega
  · simp [Plan.gates,size,c.limit,Nat.lt_of_not_ge le,Entry.admitted,le]

theorem pass (arity : args.length = e.provider.params.length) :
    ∃ r, c.plan.body.eval xs (initial xs args steps cells frames calls) = some r ∧
      r.output.reverse = (e.provider.run [xs] args).1 ∧
      r.env c.plan.result = (e.provider.run [xs] args).2 ∧
      r.sink = (e.provider.pass [xs] args).1.sink ∧
      r.sink.high ≤ e.provider.width xs.length := by
  obtain ⟨r,hr,⟨out,vars,_⟩,_⟩ := lower_sound c.code (slot_inj _) xs _
    (e.provider.start [xs] args)
    ⟨rfl,initial_ok _ _ xs args steps cells frames calls c.one c.distinct arity,rfl⟩ 0 rfl
  refine ⟨r,hr,congrArg (fun s : Stream.Sink => s.data.reverse) out,vars _ _ c.result,out,?_⟩
  rw [out]
  exact (e.pass_bounded xs args).2

theorem correct (host : List Word → Bool) (len : xs.length < 2^32)
    (arity : args.length = e.provider.params.length) :
    c.plan.execute xs args steps cells frames calls host =
      some (e.run xs args (allowance steps cells frames) calls.toNat host) := by
  simp only [Plan.execute, c.gates xs args steps cells frames calls len,
    bind, Option.bind_some, Entry.run]
  split
  · obtain ⟨r,hr,out,flag,_⟩ := c.pass xs args steps cells frames calls arity
    simp only [hr,Option.bind_some,pure,Plan.finish,out,flag,settle_eq]
    by_cases empty : calls.toNat = 0
    · simp [empty]
    · simp [empty,Nat.pos_of_ne_zero empty]
  · rfl

end Prepared
end Lorenz.Plugin
