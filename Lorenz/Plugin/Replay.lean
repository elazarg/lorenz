import Lorenz.Proof.Client
import Lorenz.Plugin.Source
import Lorenz.Plugin.Packed.Deployment

/-!
# Checking source texts and submitted bytes together

Compute a witness with `replay src bytes cap (by decide +kernel) (by decide +kernel)`.
The witness relates the exact import graph, the plugin entry and the
checked bytes. No code generator, file lookup or external engine is needed.
-/
namespace Lorenz.Plugin
open Named (Source)
open Wasm (Word Bill)

abbrev Client (src : Source) := src.Program (P := fun _ => Entry) parse

structure Replay (src : Source) (bytes : ByteArray) (cap : Bill) (k : Packing := .words) where
  client : Client src
  certificate : Certificate client.parsed bytes k
  within : certificate.deployment.Fits cap

def client? (src : Source) : Option (Client src) := src.program? (P := fun _ => Entry) parse

def validate? (e : Entry) (bytes : ByteArray) (cap : Bill) (k : Packing := .words) :
    Option {c : Certificate e bytes k // c.deployment.Fits cap} := do
  let .ok c := validateWith k e bytes | none
  if h : c.deployment.Fits cap then return ⟨c,h⟩ else none

/-- Keep source projections independent of binary validation. In
particular, reducing `entry` never needs to recheck the binary. -/
def replayWith (k : Packing) (src : Source) (bytes : ByteArray) (cap : Bill)
    (loaded : (client? src).isSome)
    (accepted : (validate? ((client? src).get loaded).parsed bytes cap k).isSome) :
    Replay src bytes cap k :=
  let x := (client? src).get loaded
  let c := (validate? x.parsed bytes cap k).get accepted
  ⟨x,c.val,c.property⟩

def replay (src : Source) (bytes : ByteArray) (cap : Bill)
    (loaded : (client? src).isSome)
    (accepted : (validate? ((client? src).get loaded).parsed bytes cap).isSome) :
    Replay src bytes cap :=
  replayWith .words src bytes cap loaded accepted

namespace Replay
variable {src : Source} {bytes : ByteArray} {cap : Bill}

section
variable {k : Packing} (r : Replay src bytes cap k)

abbrev entry : Entry := r.client.parsed
abbrev plan : Plan := r.certificate.plan

/-- One bill for this path, including the full fixed memory and binary. -/
def bill (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word) : Bill :=
  ⟨r.plan.tally rs args steps cells frames calls,r.plan.locals,k.pages r.plan,bytes.size⟩

/-- Use the same fixed-arity ceiling as the deployment checker. -/
theorem bounded (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (count : rs.length = r.entry.provider.readers.length) :
    (r.bill rs args steps cells frames calls).Fits cap := by
  have small := r.certificate.tally_le_deployment rs args steps cells frames calls count
  obtain ⟨ops,stack,control,rest⟩ := r.within
  exact ⟨Nat.le_trans small.1 ops,Nat.le_trans small.2.1 stack,Nat.le_trans small.2.2 control,rest⟩

end

/-- A single packed reader starts at byte zero. The fixed memory and
operation ceiling in the deployment grant apply on both denial and success. -/
theorem packed_single (r : Replay src bytes cap .bytes) (xs args : List Word)
    (steps cells frames calls : Word) (mem : Packed.Bytes) (host : List Word → Bool)
    (length : xs.length < 2^32) (count : r.entry.provider.readers.length = 1)
    (arity : args.length = r.entry.provider.params.length)
    (loaded : r.entry.admitted [xs.length] (allowance steps cells frames) = true →
      Memory.Contains (Packed.expand mem) 0 xs) :
    let lens := [BitVec.ofNat 32 xs.length]
    let result := some (r.entry.run [xs] args (allowance steps cells frames) calls.toNat host)
    let charge := r.bill [xs] args steps cells frames calls
    Packed.invoke r.plan bytes mem lens steps cells frames calls args host = result ∧
      Packed.invokeMeter r.plan bytes mem lens steps cells frames calls args host =
        (result,charge.toCost) ∧ charge.Fits cap := by
  have staged : r.entry.admitted (sizes [xs]) (allowance steps cells frames) = true →
      Memory.Staged r.plan (Packed.expand mem) [xs] := by
    intro permit i hi
    rw [r.certificate.readers,count] at hi
    have : i = 0 := by omega
    subst i
    simpa [Plan.base,r.certificate.dense,Stream.readAt] using loaded permit
  have ok := Packed.deployed r.certificate [xs] args steps cells frames calls mem host
    (by simpa [span,sizes] using length) count.symm arity staged
  exact ⟨ok.1.1,ok.1.2,r.bounded [xs] args steps cells frames calls count.symm⟩

variable (r : Replay src bytes cap)

/-- Guest execution from just the staged words, numeric arguments and callback. -/
def invoke (mem : Memory.Words) (lens : List Word)
    (steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (access : Memory.Access := {}) : Option Outcome :=
  Memory.invoke r.plan bytes mem lens steps cells frames calls args host access

theorem run (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.entry.provider.readers.length)
    (arity : args.length = r.entry.provider.params.length)
    (loaded : r.entry.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan mem rs) :
    let used := (r.entry.provider.pass rs args).1.sink.high
    let expected := some (r.entry.run rs args (allowance steps cells frames) calls.toNat host)
    let run := fun a => r.invoke mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host a
    run {} = expected ∧ run (Memory.regions r.plan (sizes rs) used) = expected :=
  r.certificate.deployed rs args steps cells frames calls mem host len count arity loaded

/-- A two-reader ABI leaves a full stride after the first input, even
when only a short prefix of that region is initialized. -/
theorem staged_pair {xs ys : List Word} {mem : Memory.Words} {stride : Nat}
    (count : r.entry.provider.readers.length = 2) (limit : r.entry.limit = stride)
    (uniform : r.entry.caps = []) (left : Memory.Contains mem 0 xs) (right : Memory.Contains mem stride ys) :
    Memory.Staged r.plan mem [xs,ys] :=
  Memory.staged_pair (r.certificate.readers.trans count) (r.certificate.limit.trans limit)
    r.certificate.dense (r.certificate.caps.trans uniform) left right

/-- A request has the same outcome and charge with a watch on every
access. The path fits both the request's ceiling and the module caps. -/
theorem metered (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.entry.provider.readers.length)
    (arity : args.length = r.entry.provider.params.length)
    (loaded : r.entry.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan mem rs) :
    let used := (r.entry.provider.pass rs args).1.sink.high
    let charge := r.bill rs args steps cells frames calls
    let expected :=
      (some (r.entry.run rs args (allowance steps cells frames) calls.toNat host),charge.toCost)
    let go := fun a => Memory.invokeMeter r.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host a
    go {} = expected ∧ go (Memory.regions r.plan (sizes rs) used) = expected ∧
      charge.toCost.Le (r.plan.boundAt (sizes rs)) ∧ charge.Fits cap := by
  obtain ⟨plain,watch,_⟩ := r.certificate.deployed_meter rs args steps cells frames calls
    mem host len count arity loaded
  exact ⟨plain,watch,r.plan.tally_le_boundAt rs args steps cells frames calls,r.bounded rs args steps cells frames calls count⟩

/-- A single-reader deployment needs only an initialized prefix at
address zero. A denied request can start with completely arbitrary memory. -/
theorem metered_single (xs : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32) (count : r.entry.provider.readers.length = 1)
    (arity : r.entry.provider.params = [])
    (loaded : r.entry.admitted [xs.length] (allowance steps cells frames) = true →
      Memory.Contains mem 0 xs) :
    let used := (r.entry.provider.pass [xs] []).1.sink.high
    let charge := r.bill [xs] [] steps cells frames calls
    let expected :=
      (some (r.entry.run [xs] [] (allowance steps cells frames) calls.toNat host),charge.toCost)
    let go := fun a => Memory.invokeMeter r.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [] host a
    go {} = expected ∧ go (Memory.regions r.plan [xs.length] used) = expected ∧
      charge.toCost.Le (r.plan.boundAt [xs.length]) ∧ charge.Fits cap := by
  refine r.metered [xs] [] steps cells frames calls mem host
    (by simpa [span,sizes] using len) count.symm (by rw [arity]; rfl) ?_
  intro gate i hi
  rw [r.certificate.readers,count] at hi
  have zero : i = 0 := by omega
  subst i
  simpa [Plan.base,r.certificate.dense,Stream.readAt] using loaded gate

end Replay
end Lorenz.Plugin
