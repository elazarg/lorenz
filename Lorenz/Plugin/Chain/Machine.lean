import Lorenz.Plugin.Chain.Trace
import Lorenz.Plugin.Chain.Arguments
import Lorenz.Plugin.Chain.Read

/-!
# Executing a checked wrapper on one memory

Test the length and resource gates before any load. The first call
returns a flag and a length. Only its success edge reaches the second
call, the only function allowed to publish.
-/
namespace Lorenz.Plugin.Chain
open Memory (Access Machine Words)
open Wasm (Cost Word)

structure Watch where
  first : Access := {}
  last : Access := {}

/-- Give each function the initialized reader prefixes and its own
scratch peak, including stores later discarded by a checkpoint. -/
def watch (c : Chain) (m : Image) (rs : Stream.Readers) (args : List Word) : Watch :=
  let left := rs.take c.cut
  let x := args.take c.splitAt
  let middle := (c.first.provider.run left x).1
  let right := middle :: rs.drop c.cut
  ⟨Memory.regions m.first (sizes left) (c.first.provider.pass left x).1.sink.high,
   Memory.regions m.last (sizes right) (c.last.provider.pass right (args.drop c.splitAt)).1.sink.high⟩

def Watch.Covers (w : Watch) (c : Chain) (m : Image) (rs : Stream.Readers) (args : List Word) : Prop :=
  let left := rs.take c.cut
  let x := args.take c.splitAt
  let sent := c.first.provider.run left x
  let right := sent.1 :: rs.drop c.cut
  w.first.Covers m.first (sizes left) (c.first.provider.pass left x).1.sink.high ∧
    (sent.2 ≠ 0 →
      w.last.Covers m.last (sizes right) (c.last.provider.pass right (args.drop c.splitAt)).1.sink.high)

def Image.dispatch (m : Image) (before : Machine) (host : List Word → Bool) (w : Watch) :
    Option Outcome × Cost :=
  let g := Memory.gateMeter m.gate before.env
  match g.1 with
  | none => (none,g.2)
  | some false => (some ⟨0,none⟩,g.2)
  | some true =>
    let a := Memory.meter m.first (m.firstState before) w.first
    match a.1 with
    | none => (none,appendCost g.2 a.2)
    | some out =>
      if out.env m.first.result = 0 then (some ⟨1,none⟩,m.invalidFee g.2 a.2)
      else
        let z := Memory.meter m.last (m.lastState before out) w.last
        match z.1 with
        | none => (none,m.lastFee g.2 a.2 z.2)
        | some done =>
          (some (Memory.finish m.last done host),
            m.finishFee g.2 a.2 z.2 (done.env m.last.result) (done.env 4))

/-- As in `Memory.invokeMeter`, only the first component is meaningful
on malformed bytes or a trapped access. -/
def invokeMeter (m : Image) (bytes : ByteArray) (mem : Words) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (w : Watch := {}) : Option Outcome × Cost :=
  match read m bytes with
  | .ok () => m.dispatch (Memory.fromWords mem lens steps cells frames calls args) host w
  | .error _ => (none,⟨0,0,0⟩)

end Lorenz.Plugin.Chain
