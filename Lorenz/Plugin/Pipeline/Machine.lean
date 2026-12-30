import Lorenz.Plugin.Pipeline.Meter
import Lorenz.Plugin.Pipeline.Read
import Lorenz.Plugin.Pipeline.Entry
import Lorenz.Plugin.Deployment

/-!
# Executing the checked wrapper

A helper has its own argument list, scratch region and access watch.
The wrapper keeps only the returned length. Its next call sees the
memory left by the previous call, including discarded temporary words.
-/
namespace Lorenz.Plugin.Pipeline
open Memory (Access Machine Words)
open Wasm (Word Env Cost)

abbrev Watch := List Access

/-- A separate access mask for every call. Reusing storage does not
carry over the previous occupant's permission to read a word. -/
structure Region where
  plan : Plan
  sizes : List Nat
  high : Nat

def Region.access (r : Region) : Access := Memory.regions r.plan r.sizes r.high

def permits : List Region → Watch → Prop
  | [], _ => True
  | r :: rs, w => (w.headD {}).Covers r.plan r.sizes r.high ∧ permits rs w.tail

theorem unrestricted (rs : List Region) : permits rs [] := by
  induction rs with
  | nil => trivial
  | cons _ _ ih => exact ⟨Memory.default_covers ..,ih⟩

theorem restricted (rs : List Region) : permits rs (rs.map Region.access) := by
  induction rs with
  | nil => trivial
  | cons _ _ ih => exact ⟨Memory.regions_cover ..,ih⟩

def regions : Pipeline → Route → Stream.Readers → List Word → List Region
  | .last e, route, rs, args =>
    [⟨route.start.plan,sizes rs,(e.provider.pass rs args).1.sink.high⟩]
  | .more e t, .more a rest, rs, args =>
    let left := rs.take e.provider.readers.length
    let xs := args.take e.provider.params.length
    let sent := e.provider.run left xs
    ⟨a.plan,sizes left,(e.provider.pass left xs).1.sink.high⟩ ::
      (if sent.2 = 0 then [] else
        t.regions rest (sent.1 :: rs.drop e.provider.readers.length) (args.drop e.provider.params.length))
  | .more .., .last _, _, _ => []

def watch (c : Pipeline) (m : Image) (rs : Stream.Readers) (args : List Word) : Watch :=
  (c.regions m.route rs args).map Region.access

def Call.enter (a : Call) (env : Env) (mem : Words) : Machine :=
  ⟨Scalar.values (a.args.map env),mem,false⟩

def Route.execute (middle : Nat) (host : List Word → Bool) :
    Route → Env → Words → Watch → Option Outcome × Cost
  | .last a, env, mem, w =>
    let z := Memory.meter a.plan (a.enter env mem) (w.headD {})
    match z.1 with
    | none => (none,appendCost a.fee z.2)
    | some done => (some (Memory.finish a.plan done host),
        a.settle z.2 (done.env a.plan.result) (done.env 4))
  | .more a rest, env, mem, w =>
    let z := Memory.meter a.plan (a.enter env mem) (w.headD {})
    match z.1 with
    | none => (none,appendCost a.fee z.2)
    | some done =>
      if done.env a.plan.result = 0 then (some ⟨1,none⟩,a.forward z.2 Memory.ret)
      else
        let next := rest.execute middle host (Wasm.store env middle (done.env a.plan.slots))
          done.mem w.tail
        (next.1,a.forward z.2 next.2)

def Image.dispatch (m : Image) (before : Machine) (host : List Word → Bool) (w : Watch) :
    Option Outcome × Cost :=
  let g := Memory.gateMeter m.gate before.env m.saves
  match g.1 with
  | none => (none,g.2)
  | some false => (some ⟨0,none⟩,g.2)
  | some true =>
    let v := Saves.values (m.gate.gateEnv before.env) m.gate.arity m.saves.all
    let r := m.route.execute m.middle host v before.mem w
    (r.1,appendCost g.2 r.2)

/-- Only the outcome component is meaningful on malformed bytes or a trap. -/
def invokeMeter (m : Image) (bytes : ByteArray) (mem : Words) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (w : Watch := []) : Option Outcome × Cost :=
  match read m bytes with
  | .ok () => m.dispatch (Memory.fromWords mem lens steps cells frames calls args) host w
  | .error _ => (none,⟨0,0,0⟩)

end Lorenz.Plugin.Pipeline
