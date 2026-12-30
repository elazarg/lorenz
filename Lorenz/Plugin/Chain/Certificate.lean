import Lorenz.Plugin.Chain.Bound
import Lorenz.Plugin.Chain.Gate
import Lorenz.Plugin.Chain.Read

/-!
# Checking the wrapper, its call sites and both stage plans

The guest has at most two live function activations. The two helpers
never coexist on the call stack. The module owns one fixed memory.
-/
namespace Lorenz.Plugin.Chain
open Wasm (Bill Cost)

private def need (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def prepare {c : Chain} (first : Plugin.Prepared c.first) (last : Plugin.Prepared c.last) :
    Except String (Prepared c) := do
  let ⟨locals⟩ ← need (c.arity + 2 ≤ Wasm.maxLocals) "too many combined plugin parameters"
  let ⟨clock⟩ ← need (c.work < 2^32) "combined step budget exceeds a 32-bit word"
  let ⟨address⟩ ← need (c.output < 2^30) "combined inputs and intermediate exceed the address space"
  let ⟨room⟩ ← need (c.pages ≤ 65536 ∧ c.capacity ≤ c.pages * 16384)
    "combined inputs and scratch exceed the address space"
  match fees : c.prices with
  | none => throw "combined plugin prices exceed expression size or depth limits"
  | some (time,space) => return ⟨first,last,time,space,fees,clock,address,room,locals⟩

structure Certificate (c : Chain) (bytes : ByteArray) extends Prepared c where
  decoded : read toPrepared.image bytes = .ok ()

def certify {c : Chain} (a : Prepared c) (bytes : ByteArray) :
    Except String (Certificate c bytes) :=
  if bytes.size > Wasm.maxModuleBytes then .error "WebAssembly module too large" else
  match ok : read a.image bytes with
  | .error why => .error why
  | .ok () => .ok ⟨a,ok⟩

/-- Reader zero holds the producer's output. All others are external. -/
def consumerLimit (c : Chain) : Nat → Nat
  | 0 => c.first.provider.width c.limit
  | _+1 => c.limit

namespace Certificate
variable {c : Chain} {bytes : ByteArray} (a : Certificate c bytes)

/-- Price each consumer scan at the limit for its own reader. -/
def lastCeiling : Cost :=
  a.image.last.body.withPaths c.consumerLimit (a.image.last.body.ceiling c.last.limit)

def bill : Bill :=
  let m := a.image
  ⟨m.bound (m.first.body.ceiling c.limit) a.lastCeiling,
    m.gate.locals + max m.first.locals m.last.locals,c.pages,bytes.size⟩

/-- Any cost cap established using the uniform consumer limit still suffices. -/
theorem bill_le_uniform :
    a.bill.toCost.Le (a.image.bound (a.image.first.body.ceiling c.limit)
      (a.image.last.body.ceiling c.last.limit)) :=
  a.image.bound_mono (.refl _) (Code.withPaths_le ..)

/-- The producer need not fill its whole buffer. Price all possible
consumer paths at the promised width for these input lengths. -/
def boundAt (ns : List Nat) : Cost :=
  let left := ns.take c.cut
  let right := c.first.provider.widthAt left :: ns.drop c.cut
  a.image.bound (a.image.first.body.ceilingAt c.limit left)
    (a.image.last.body.withPaths (fun i => right[i]?.getD 0) a.lastCeiling)

theorem boundAt_le (ns : List Nat) : (a.boundAt ns).Le a.bill.toCost :=
  a.image.bound_mono (Code.ceilingAt_le ..) (Code.withPaths_le ..)

end Certificate
end Lorenz.Plugin.Chain
