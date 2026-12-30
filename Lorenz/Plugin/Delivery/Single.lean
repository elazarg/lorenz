import Lorenz.Plugin.Delivery.Meter
import Lorenz.Plugin.Mixed.Address

/-!
# Ordered delivery from a single pass

The guest runs the provider once. The first host reply and the remaining
call grant determine which further imports it visits. Replaying those
replies supplies the exact attempt ledger, including a host interruption.
The meter charges completion of the terminal check even on interruption.
-/
namespace Lorenz.Plugin.Delivery.Single
open Wasm (Word Cost)
open Memory (Access Machine)

/-- The physical input type is fixed by the decoded storage width. -/
def Storage : Packing → Type
  | .words => Memory.Words
  | .bytes | .byteInput => Packed.Bytes

def expand (p : Plan) : (k : Packing) → Storage k → Memory.Words
  | .words, mem => mem
  | .bytes, mem => Packed.expand mem
  | .byteInput, mem => Mixed.expand p mem

private def terminal (k : Packing) (p : Plan) (m : Machine) (host : List Word → Bool)
    (a : Access) : Option Outcome :=
  match k with
  | .words => (Memory.run p m a).map (fun out => Memory.finish p out host)
  | .byteInput => (Memory.run p m a).map (fun out => Mixed.finish p out host)
  | .bytes =>
    let body := Packed.Write.narrow p.body
    (Memory.execute p a body p.first (m.afterGates p)).map (fun out => Packed.finish p out host)

private def first (k : Packing) (p : Plan) (m : Machine) (host : List Word → Bool)
    (a : Access) : Option Outcome := do
  if ← p.gates m.env then terminal k p m host a else return ⟨0,none⟩

/-- Decode the complete module, including every ordered import, before
executing the physical pass and continuing after any explicit refusal. -/
def invoke (ports : Ports) (k : Packing) (p : Plan) (bytes : ByteArray) (mem : Storage k)
    (lens : List Word) (steps cells frames calls : Word) (args : List Word) (host : Host)
    (access : Access := {}) : Option Receipt := do
  let .ok () := readPorts ports k p bytes | none
  let m := Memory.fromWords (expand p k mem) lens steps cells frames calls args
  let initialReply ← first k p m (primary ports host) access
  return resume ports initialReply calls.toNat host

/-- The word shift and the byte mask have equal cost. The logical meter
therefore prices both representations, including all later attempts. -/
def invokeMeter (ports : Ports) (k : Packing) (p : Plan) (bytes : ByteArray) (mem : Storage k)
    (lens : List Word) (steps cells frames calls : Word) (args : List Word) (host : Host)
    (access : Access := {}) : Option Receipt × Cost :=
  match readPorts ports k p bytes with
  | .error _ => (none,Memory.zero)
  | .ok () =>
    let m := Memory.fromWords (expand p k mem) lens steps cells frames calls args
    continueMeter ports calls host (Memory.dispatch p m (primary ports host) access)

variable {e : Entry} {bytes : ByteArray} {k : Packing} {ports : Ports}
    (c : Certificate e bytes k ports)

/-- A certified byte store, including a write that is later rolled back,
preserves its value. The two ABI offsets select the same payload. -/
private theorem terminal_ok {m out : Machine} {a : Access} (host : List Word → Bool)
    (byte : k = .bytes → Packed.Write.Bytes m.mem)
    (run : Memory.run c.plan m a = some out) :
    terminal k c.plan m host a = some (Memory.finish c.plan out host) := by
  cases k with
  | words => simp only [terminal,run,Option.map_some]
  | byteInput => simp only [terminal,run,Option.map_some,Mixed.finish_eq _ _ _ c.address]
  | bytes =>
    have narrow := (Packed.Write.body (c.writable rfl) (byte rfl) run).2
    simp only [terminal,narrow,Option.map_some,Packed.finish_eq _ _ _ c.address]

variable (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Storage k) (host : Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged c.plan (expand c.plan k mem) rs)
include len count arity loaded

private theorem primary_ok (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    let m := Memory.start rs args steps cells frames calls (expand c.plan k mem)
    let port := primary ports host
    let expected := some (e.run rs args (allowance steps cells frames) calls.toNat port)
    first k c.plan m port a = expected ∧
      Memory.dispatch c.plan m port a = (expected,c.plan.tally rs args steps cells frames calls) := by
  intro m port expected
  have gate : c.plan.gates m.env =
      some (e.admitted (sizes rs) (allowance steps cells frames)) :=
    c.gates rs args steps cells frames calls len count
  have tally := Memory.dispatch_tally c.toPrepared rs args steps cells frames calls (expand c.plan k mem)
    port len count arity loaded a cover
  suffices first k c.plan m port a = expected ∧ (Memory.dispatch c.plan m port a).1 = expected from
    ⟨this.1,Prod.ext this.2 tally⟩
  unfold expected
  rw [← c.correct rs args steps cells frames calls port len count arity]
  simp only [Plan.execute,first,Memory.dispatch,Memory.gateMeter_gates,bind,Option.bind_some,
    gate,c.gates rs args steps cells frames calls len count]
  cases permit : e.admitted (sizes rs) (allowance steps cells frames) with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    obtain ⟨r,out,pass,charged,_,_,result⟩ := Memory.prepared_access c.toPrepared rs args
      steps cells frames calls (expand c.plan k mem) len count arity ((e.admitted_iff _ _).mp permit).1
      (loaded permit)
    have billed := charged a (cover permit)
    change Memory.meter c.plan m a = _ at billed
    have run : Memory.run c.plan m a = some out :=
      (Memory.meter_run _ _ a).symm.trans (congrArg Prod.fst billed)
    have settled := terminal_ok c port (by
      intro eq
      subst k
      exact Packed.expanded mem) run
    simp [billed,settled,pass,result]

/-- An access policy must cover the examined regions only if the gates
admit this request. Denial needs no initialized reader memory. -/
theorem deployed_for (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let pub := e.publication rs args (allowance steps cells frames)
    let receipt := finish ports pub calls.toNat host
    let base := c.plan.tally rs args steps cells frames calls
    let cost := {base with ops := base.ops + receipt.extraOps}
    invoke ports k c.plan bytes mem lens steps cells frames calls args host a = some receipt ∧
      invokeMeter ports k c.plan bytes mem lens steps cells frames calls args host a =
        (some receipt,cost) := by
  obtain ⟨reply,meter⟩ := primary_ok c rs args steps cells frames calls mem host
    len count arity loaded a cover
  rw [Entry.run_publication] at reply meter
  dsimp only
  rw [invoke,invokeMeter,c.parsedPorts,Memory.fromWords_start]
  refine ⟨?_,?_⟩
  · simp only [reply,bind,Option.bind_some,pure]
    exact congrArg some (resume_finish ..)
  · simp only [meter]
    exact continueMeter_ok ..

/-- Both executions recover the complete source receipt, including the
ordered replies. The charge covers the first attempt and each additional
split and call, within both the request bound and the deployed bill. -/
theorem deployed :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let used := (e.provider.pass rs args).1.sink.high
    let pub := e.publication rs args (allowance steps cells frames)
    let receipt := finish ports pub calls.toNat host
    let base := c.plan.tally rs args steps cells frames calls
    let cost := {base with ops := base.ops + receipt.extraOps}
    let bound := ports.meter (c.plan.boundAt (sizes rs))
    let agree := fun a =>
      invoke ports k c.plan bytes mem lens steps cells frames calls args host a = some receipt ∧
      invokeMeter ports k c.plan bytes mem lens steps cells frames calls args host a =
        (some receipt,cost)
    agree {} ∧ agree (Memory.regions c.plan (sizes rs) used) ∧
      cost.Le bound ∧ bound.Le c.deployment.toCost := by
  have ok := deployed_for c rs args steps cells frames calls mem host len count arity loaded
  exact ⟨ok {} (fun _ => Memory.default_covers ..),ok _ (fun _ => Memory.regions_cover ..),
    cost_le ports _ calls host (c.plan.tally_le_boundAt ..),
    c.request_le_deployment _ (by simpa using count)⟩

end Lorenz.Plugin.Delivery.Single
