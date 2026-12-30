import Lorenz.Plugin.Packed.Address
import Lorenz.Plugin.MemoryMeter

/-!
# From packed plugin bytes and byte memory to the checked stream

The byte guest reads unsigned values, stores the low byte and passes a
byte offset and element count to the host. The meter uses the logical
machine. Its addresses coincide by `index_eq`. The checker proves that
even stores in later discarded segments write representable values.
-/
namespace Lorenz.Plugin.Packed
open Wasm (Word Cost)
open Memory (Access)

abbrev Bytes := Nat → UInt8

def expand (mem : Bytes) : Memory.Words := fun i => BitVec.ofNat 32 (mem i).toNat

theorem expanded (mem : Bytes) : Write.Bytes (expand mem) := by
  intro i
  have := (mem i).toNat_lt
  rw [expand,BitVec.toNat_ofNat]
  omega

/-- Indexing is by byte, using the logical cell identified by `index_eq`.
The narrowing mask models the low-byte store within one instruction. -/
def invoke (p : Plan) (bytes : ByteArray) (mem : Bytes) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Outcome := do
  let .ok () := readWith .bytes p bytes | none
  let m := Memory.fromWords (expand mem) lens steps cells frames calls args
  if ← p.gates m.env then
    let out ← Memory.execute p access (Write.narrow p.body) p.first (m.afterGates p)
    return finish p out host
  else return ⟨0,none⟩

/-- Both index calculations take a local read, a constant and one
binary instruction. Loads and stores each remain one instruction.
The logical meter is valid on a checked module by `deployed_for`. -/
def invokeMeter (p : Plan) (bytes : ByteArray) (mem : Bytes) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Outcome × Cost :=
  match readWith .bytes p bytes with
  | .error _ => (none,Memory.zero)
  | .ok () =>
    Memory.dispatch p (Memory.fromWords (expand mem) lens steps cells frames calls args) host access

variable {e : Entry} {bytes : ByteArray} (c : Certificate e bytes .bytes)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Bytes) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged c.plan (expand mem) rs)
include len count arity loaded

/-- Denial needs neither initialized input nor permission to read memory.
On admission, stale bytes past a reader's live prefix are immaterial. -/
theorem deployed_for (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let expected := some (e.run rs args (allowance steps cells frames) calls.toNat host)
    invoke c.plan bytes mem lens steps cells frames calls args host a = expected ∧
    invokeMeter c.plan bytes mem lens steps cells frames calls args host a =
      (expected, c.plan.tally rs args steps cells frames calls) := by
  let m := Memory.start rs args steps cells frames calls (expand mem)
  have gate : c.plan.gates m.env =
      some (e.admitted (sizes rs) (allowance steps cells frames)) :=
    c.gates rs args steps cells frames calls len count
  have tally := Memory.dispatch_tally c.toPrepared rs args steps cells frames calls (expand mem)
    host len count arity loaded a cover
  dsimp only
  rw [invoke,invokeMeter,c.parsed,Memory.fromWords_start]
  refine ⟨?_,Prod.ext ?_ tally⟩ <;>
    rw [← c.correct rs args steps cells frames calls host len count arity] <;>
    simp only [Plan.execute,Memory.dispatch,Memory.gateMeter_gates,bind,Option.bind_some,
      show c.plan.gates (Memory.start rs args steps cells frames calls (expand mem)).env = _ from gate,
      c.gates rs args steps cells frames calls len count] <;>
    cases permit : e.admitted (sizes rs) (allowance steps cells frames)
  all_goals try rfl
  all_goals
    obtain ⟨r,out,pass,charged,_,_,result⟩ := Memory.prepared_access c.toPrepared rs args
      steps cells frames calls (expand mem) len count arity ((e.admitted_iff _ _).mp permit).1
      (loaded permit)
    have ran : Memory.run c.plan m a = some out :=
      (Memory.meter_run _ _ a).symm.trans (congrArg Prod.fst (charged a (cover permit)))
    have narrow := (Write.body (c.writable rfl) (expanded mem) ran).2
    simp only [m] at narrow
    simp only [charged a (cover permit),narrow,pass,← finish_eq _ _ _ c.address,result,
      Option.bind_some,pure,ite_true]

/-- The guest and the exact meter agree with the stream under both
ordinary memory and an access watch. All three machine costs satisfy
the deployment ceiling and the quote for these lengths. -/
theorem deployed :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let used := (e.provider.pass rs args).1.sink.high
    let expected := some (e.run rs args (allowance steps cells frames) calls.toNat host)
    let cost := c.plan.tally rs args steps cells frames calls
    let agree := fun a =>
      invoke c.plan bytes mem lens steps cells frames calls args host a = expected ∧
      invokeMeter c.plan bytes mem lens steps cells frames calls args host a = (expected,cost)
    agree {} ∧ agree (Memory.regions c.plan (sizes rs) used) ∧
    cost.Le (c.plan.boundAt (sizes rs)) ∧ (c.plan.boundAt (sizes rs)).Le c.deployment.toCost := by
  have ok := deployed_for c rs args steps cells frames calls mem host len count arity loaded
  exact ⟨ok {} (fun _ => Memory.default_covers ..),ok _ (fun _ => Memory.regions_cover ..),
    c.plan.tally_le_boundAt ..,c.boundAt_le_deployment _ (by simpa using count)⟩

end Lorenz.Plugin.Packed
