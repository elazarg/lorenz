import Lorenz.Plugin.Chain.Deployed
import Lorenz.Plugin.Chain.Source
import Lorenz.Proof.Client

/-!
# Binding a two-pass certificate to the client's source graph

The two implementation hints avoid replaying a search in the kernel.
Each supplied lowering must have proved semantics, and the independent
reader checks all submitted bytes against the selected pair.
-/
namespace Lorenz.Plugin.Chain

abbrev Client (src : Named.Source) := src.Program (P := fun _ => Chain) parse
abbrev Strategy := (e : Entry) → Except String (Plugin.Prepared e)

structure Replay (src : Named.Source) (bytes : ByteArray) (bill : Wasm.Bill) where
  client : Client src
  certificate : Certificate client.parsed bytes
  price : certificate.bill = bill

def client? (src : Named.Source) : Option (Client src) :=
  src.program? (P := fun _ => Chain) parse

def check? (c : Chain) (bytes : ByteArray) (bill : Wasm.Bill) (first last : Strategy) :
    Option {x : Certificate c bytes // x.bill = bill} := do
  let l ← (first c.first).toOption
  let r ← (last c.last).toOption
  let p ← (prepare (c := c) l r).toOption
  let x ← (certify p bytes).toOption
  if h : x.bill = bill then return ⟨x,h⟩ else none

def replay (src : Named.Source) (bytes : ByteArray) (bill : Wasm.Bill) (first last : Strategy)
    (loaded : (client? src).isSome)
    (accepted : (check? ((client? src).get loaded).parsed bytes bill first last).isSome) :
    Replay src bytes bill :=
  let x := (client? src).get loaded
  let y := (check? x.parsed bytes bill first last).get accepted
  ⟨x,y.val,y.property⟩

namespace Replay
open Wasm (Word)
variable {src bytes bill} (r : Replay src bytes bill)

abbrev plan : Image := r.certificate.image

def invoke (mem : Memory.Words) (lens : List Word) (steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (w : Watch := {}) : Option Outcome :=
  (invokeMeter r.plan bytes mem lens steps cells frames calls args host w).1

/-- The checked deployment has an exact module bill. Each invocation
also has a (usually much smaller) bound computed from the input lengths. -/
theorem metered (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.client.parsed.readers)
    (arity : args.length = r.client.parsed.params)
    (loaded : r.client.parsed.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan.gate mem rs) :
    let fee := r.plan.tally rs args steps cells frames calls
    let expected :=
      (some (r.client.parsed.run rs args (allowance steps cells frames) calls.toNat host),fee)
    let go := fun mask => invokeMeter r.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host mask
    go {} = expected ∧ go (r.client.parsed.watch r.plan rs args) = expected ∧
      fee.Le (r.certificate.boundAt (sizes rs)) ∧
      (r.certificate.boundAt (sizes rs)).Le bill.toCost := by
  have h := r.certificate.deployed rs args steps cells frames calls len count arity mem host loaded
  rw [r.price] at h
  exact h

end Replay
end Lorenz.Plugin.Chain
