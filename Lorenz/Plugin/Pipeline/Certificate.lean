import Lorenz.Plugin.Pipeline.Ceiling
import Lorenz.Plugin.Pipeline.Read

/-!
# One certificate for the sequence of private calls

The gate and at most one helper are live at any instant. The guest
reserves a single fixed memory including the alternating buffers.
-/
namespace Lorenz.Plugin.Pipeline

private def need (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def prepare {c : Pipeline} (code : Lowered c) : Except String (Prepared c) := do
  let ⟨sized⟩ ← need c.Sized "inconsistent intermediate reader limit"
  let ⟨locals⟩ ← need (c.arity + 2 ≤ Wasm.maxLocals) "too many combined plugin parameters"
  let ⟨clock⟩ ← need (c.work < 2^32) "combined step budget exceeds a 32-bit word"
  let ⟨address⟩ ← need (c.second < 2^30) "combined inputs and intermediate exceed the address space"
  let ⟨space⟩ ← need (c.pages ≤ 65536 ∧ c.footprint ≤ c.pages * 16384)
    "combined inputs and scratch exceed the address space"
  let ⟨room⟩ ← need (c.capacity < 2^32) "combined cell budget exceeds a 32-bit word"
  match fees : c.prices with
  | none => throw "combined plugin prices exceed expression size or depth limits"
  | some (time,cells) => return ⟨code,time,cells,fees,sized,clock,room,address,space,locals⟩

structure Certificate (c : Pipeline) (bytes : ByteArray) extends Prepared c where
  decoded : read toPrepared.image bytes = .ok ()

def certify {c : Pipeline} (a : Prepared c) (bytes : ByteArray) :
    Except String (Certificate c bytes) :=
  if bytes.size > Wasm.maxModuleBytes then .error "WebAssembly module too large" else
  match ok : read a.image bytes with
  | .error why => .error why
  | .ok () => .ok ⟨a,ok⟩

def Certificate.bill {c : Pipeline} {bytes : ByteArray} (a : Certificate c bytes) : Wasm.Bill :=
  ⟨a.bound,a.image.gate.locals + a.image.route.locals,c.pages,bytes.size⟩

end Lorenz.Plugin.Pipeline
