import Lorenz.Plugin.Certificate
import Lorenz.Plugin.Memory

/-!
# From submitted bytes and initialized memory to one host decision

All control, counters and offsets use the supported instruction grammar.
The host sees only the slice specified in the call. It may choose either
reply. Its own effects and work are external to the guest.
-/
namespace Lorenz.Plugin
open Wasm (Word)

namespace Memory

def finish (p : Plan) (m : Machine) (host : List Word → Bool) : Outcome :=
  if m.env p.result = 0 then ⟨1,none⟩
  else if (m.env 4).toNat = 0 then ⟨2,none⟩
  else
    let offset := BitVec.ofNat 32 (4 * p.scratch)
    let payload := slice m.mem (offset.toNat / 4) (m.env p.slots).toNat
    ⟨if host payload then 4 else 3,some payload⟩

/-- Put the raw lengths and allowances into the ABI's argument slots. -/
def fromWords (mem : Words) (lens : List Word) (steps cells frames calls : Word)
    (args : List Word) : Machine :=
  ⟨Scalar.values (rawArguments lens args steps cells frames calls),mem,false⟩

theorem fromWords_start (mem : Words) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) :
    fromWords mem ((sizes rs).map (BitVec.ofNat 32)) steps cells frames calls args =
      start rs args steps cells frames calls mem := by
  rw [fromWords, raw_arguments, start, initial_env]

/-- The guest receives one i32 per reader and a linear memory. It has no
separate reference to the source inputs or their list representations. -/
def invoke (p : Plan) (bytes : ByteArray) (mem : Words) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Outcome := do
  let .ok () := read p bytes | none
  let m := fromWords mem lens steps cells frames calls args
  if ← p.gates m.env then
    return finish p (← run p m access) host
  else return ⟨0,none⟩

theorem default_covers (p : Plan) (ns : List Nat) (used : Nat) :
    Access.Covers {} p ns used :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- One pass supplies both the terminal decision and the instruction count.
This holds for any access mask that covers the initialized prefixes and
the actual scratch footprint, even when a checkpoint shrinks the payload. -/
theorem prepared_access {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (size : Within (sizes rs) e.limit e.caps)
    (loaded : Staged c.plan mem rs) :
    let s := initial rs args steps cells frames calls
    let m := start rs args steps cells frames calls mem
    let used := (e.provider.pass rs args).1.sink.high
    ∃ r out, c.plan.body.eval rs s = some r ∧
      (∀ a : Access, a.Covers c.plan (sizes rs) used →
        meter c.plan m a = (some out, c.plan.body.spent rs s)) ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      ∀ host, finish c.plan out host = c.plan.finish r calls host := by
  obtain ⟨r,src,_,_,buffer,_⟩ := c.pass rs args steps cells frames calls count arity size
  obtain ⟨out,_,ok,flag,quota,payload⟩ := prepared_sound c rs args steps cells frames calls mem
    len count arity size loaded src buffer
  dsimp only
  rw [← buffer]
  refine ⟨r,out,src,ok.charged,flag,quota,?_⟩
  intro host
  simp only [finish,Plan.finish,flag,quota,payload]

end Memory

namespace Certificate
variable {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)

/-- The memory and access premises are conditional. A denied invocation
works even with no initialized input and all memory access disabled. -/
theorem deployed_for (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Memory.Staged c.plan mem rs)
    (a : Memory.Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    Memory.invoke c.plan bytes mem ((sizes rs).map (BitVec.ofNat 32)) steps cells frames calls
      args host a = some (e.run rs args (allowance steps cells frames) calls.toNat host) := by
  rw [Memory.invoke, c.decoded, Memory.fromWords_start]
  change (c.plan.gates (initial rs args steps cells frames calls).env).bind _ = _
  rw [c.gates rs args steps cells frames calls len count,
    ← c.correct rs args steps cells frames calls host len count arity]
  simp only [Plan.execute,c.gates rs args steps cells frames calls len count,bind,Option.bind_some]
  split
  · rename_i permit
    obtain ⟨r,out,pass,charged,_,_,result⟩ := Memory.prepared_access c.toPrepared rs args
      steps cells frames calls mem len count arity ((e.admitted_iff _ _).mp permit).1 (loaded permit)
    have ran := (Memory.meter_run _ _ a).symm.trans (congrArg Prod.fst (charged a (cover permit)))
    simp only [ran,pass,Option.bind_some,result,pure]
  · rfl

/-- Restricting reads to each initialized prefix detects reads in stale
gaps between readers. The store mask includes even discarded writes. -/
theorem deployed (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Memory.Staged c.plan mem rs) :
    let used := (e.provider.pass rs args).1.sink.high
    let expected := some (e.run rs args (allowance steps cells frames) calls.toNat host)
    let run := fun a => Memory.invoke c.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host a
    run {} = expected ∧ run (Memory.regions c.plan (sizes rs) used) = expected := by
  have ok := c.deployed_for rs args steps cells frames calls mem host len count arity loaded
  exact ⟨ok {} (fun _ => Memory.default_covers ..),ok _ (fun _ => Memory.regions_cover ..)⟩

end Certificate
end Lorenz.Plugin
