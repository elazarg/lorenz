import Lorenz.Plugin.Replay
import Lorenz.Plugin.Mixed.Deployment

/-!
# Replay a byte-input plugin from its source graph and binary

Only the initialized prefixes of admitted readers appear in the staging
premise. The host need not preinitialize scratch or know its alignment.
The result includes the same final byte memory for unrestricted and
watched executions, even if the host declines an offer.
-/
namespace Lorenz.Plugin.Replay
open Wasm (Word Bill)
open Named (Source)

variable {src : Source} {bytes : ByteArray} {cap : Bill} (r : Replay src bytes cap .byteInput)

/-- The grant covers every machine axis. Source admission and call credit
are tracked independently of the machine cost, including on denial. -/
theorem mixed (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Packed.Bytes) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.entry.provider.readers.length)
    (arity : args.length = r.entry.provider.params.length)
    (loaded : r.entry.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan (Packed.expand mem) rs) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let b := allowance steps cells frames
    let used := (r.entry.provider.pass rs args).1.sink.high
    let result := r.entry.run rs args b calls.toNat host
    let charge := r.bill rs args steps cells frames calls
    let agree := fun post a =>
      Mixed.run r.plan bytes mem lens steps cells frames calls args host a = some ⟨result,post⟩ ∧
      Mixed.invokeMeter r.plan bytes mem lens steps cells frames calls args host a =
        (some result,charge.toCost)
    ∃ post, agree post {} ∧ agree post (Memory.regions r.plan (sizes rs) used) ∧
      Mixed.After r.plan r.entry rs args b mem post ∧
      charge.toCost.Le (r.plan.boundAt (sizes rs)) ∧ charge.Fits cap ∧
      (r.entry.usage rs args b calls.toNat).Fits b ∧
      result.remaining calls.toNat + result.spent = calls.toNat := by
  have staged : r.entry.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan (Mixed.expand r.plan mem) rs := by
    intro permit
    have fits : Within (sizes rs) r.plan.limit r.plan.caps := by
      rw [r.certificate.limit,r.certificate.caps]
      exact ((r.entry.admitted_iff _ _).mp permit).1
    exact (Mixed.staged_iff mem r.certificate.dense
      (count.trans r.certificate.readers.symm) fits).mpr (loaded permit)
  obtain ⟨⟨result,post⟩,eq,state,ran⟩ := Mixed.physical r.certificate rs args steps cells frames
    calls mem host len count arity staged
  change result = _ at eq
  subst result
  exact ⟨post,ran {} (fun _ => Memory.default_covers ..),ran _ (fun _ => Memory.regions_cover ..),
    state,r.plan.tally_le_boundAt ..,r.bounded rs args steps cells frames calls count,
    (r.entry.usage_bounded rs args _ _).2,(r.entry.conservation rs args _ _ host).2⟩

/-- A single byte reader starts at address zero. The output remains a
sequence of full words, even when every input fits in one byte. -/
theorem mixed_single (xs args : List Word) (steps cells frames calls : Word)
    (mem : Packed.Bytes) (host : List Word → Bool)
    (length : xs.length < 2^32) (count : r.entry.provider.readers.length = 1)
    (arity : args.length = r.entry.provider.params.length)
    (loaded : r.entry.admitted [xs.length] (allowance steps cells frames) = true →
      Memory.Contains (Packed.expand mem) 0 xs) :
    let lens := [BitVec.ofNat 32 xs.length]
    let result := some (r.entry.run [xs] args (allowance steps cells frames) calls.toNat host)
    let charge := r.bill [xs] args steps cells frames calls
    Mixed.invoke r.plan bytes mem lens steps cells frames calls args host = result ∧
      Mixed.invokeMeter r.plan bytes mem lens steps cells frames calls args host =
        (result,charge.toCost) ∧ charge.Fits cap := by
  have staged : r.entry.admitted (sizes [xs]) (allowance steps cells frames) = true →
      Memory.Staged r.plan (Packed.expand mem) [xs] := by
    intro permit i hi
    rw [r.certificate.readers,count] at hi
    have : i = 0 := by omega
    subst i
    simpa [Plan.base,r.certificate.dense,Stream.readAt] using loaded permit
  obtain ⟨_,⟨ran,meter⟩,_,_,_,fits,_⟩ := r.mixed [xs] args steps cells frames calls mem host
    (by simpa [span,sizes] using length) count.symm arity staged
  exact ⟨congrArg (Option.map Mixed.Receipt.outcome) ran,meter,fits⟩

end Lorenz.Plugin.Replay
