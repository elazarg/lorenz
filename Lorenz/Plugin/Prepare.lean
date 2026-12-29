import Lorenz.Plugin.Layout
import Lorenz.Plugin.Lower
import Lorenz.Plugin.Gate

/-! Resolve variables, budget formulas and memory layout once.
A prepared plan retains the evidence used to check submitted code. -/
namespace Lorenz.Plugin

/-- Hold the budgets and input length read-only. Cursors and the
output count and checkpoint are invisible to the stream. -/
def Code.scoped (slots : Nat) : Code → Bool
  | .skip | .stop => true
  | .set i e => decide (5 ≤ i ∧ i < slots) && readsBelow slots e
  | .emit e | .finish e => readsBelow slots e
  | .seq a b => a.scoped slots && b.scoped slots
  | .branch t a b => readsBelow slots t && a.scoped slots && b.scoped slots
  | .scan i b => decide (5 ≤ i ∧ i < slots) && b.scoped slots

structure Prepared (e : Entry) where
  plan : Plan
  arity : plan.arity = 5 + e.provider.params.length
  limit : plan.limit = e.limit
  slots : plan.slots = (names e.provider).length + 4
  regs : plan.arity ≤ plan.slots ∧ plan.locals ≤ Wasm.maxLocals
  result : slot (names e.provider) "$result" = some plan.result
  safe : plan.body.scoped plan.slots = true
  closed : plan.body.exits = false
  code : lower (slot (names e.provider)) e.provider.body = .ok plan.body
  reader : String
  one : e.provider.readers = [reader]
  distinct : (lengthToken reader :: e.provider.params).Nodup
  time : price e.work = some plan.steps
  space : price e.room = some plan.cells
  clock : e.work.eval e.limit < 2^32
  address : e.limit < 2^30
  memory : 0 < plan.pages ∧ plan.pages ≤ 65536 ∧ e.room.eval e.limit ≤ plan.pages * 16384

private def requireProof (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def requireValue (v : Option α) (msg : String) : Except String {x // v = some x} :=
  match v with
  | none => .error msg
  | some x => .ok ⟨x,rfl⟩

def prepare (e : Entry) : Except String (Prepared e) := do
  let f := e.provider
  let keys := names f
  let reader := f.readers.headD ""
  let ⟨h⟩ ← requireProof (f.readers = [reader]) "a plugin needs one input array"
  let ⟨valid⟩ ← requireProof ((lengthToken reader :: f.params).Nodup) "duplicate parameter"
  let ⟨length⟩ ← requireProof (e.limit < 2^30) "input region exceeds the 32-bit address space"
  let ⟨clock⟩ ← requireProof (e.work.eval e.limit < 2^32) "step budget exceeds a 32-bit word"
  let pages := max 1 ((e.room.eval e.limit + 16383) / 16384)
  let ⟨space⟩ ← requireProof (0 < pages ∧ pages ≤ 65536 ∧ e.room.eval e.limit ≤ pages * 16384)
    "input and scratch exceed the 32-bit address space"
  let ⟨steps,ts⟩ ← requireValue (price e.work) "plugin step gate exceeds the expression size or depth limit"
  let ⟨cells,cs⟩ ← requireValue (price e.room) "plugin width gate exceeds the expression size or depth limit"
  let ⟨result,found⟩ ← requireValue (slot keys "$result") "missing plugin result"
  let body ← match ok : lower (slot keys) f.body with
    | .error msg => throw msg
    | .ok p => pure (⟨p,ok⟩ : {p // lower (slot keys) f.body = .ok p})
  let p : Plan := ⟨5 + f.params.length,keys.length+4,result,e.limit,pages,steps,cells,body.val⟩
  let ⟨locals⟩ ← requireProof (p.arity ≤ p.slots ∧ p.locals ≤ Wasm.maxLocals)
    s!"plugin requires {p.locals} locals (maximum {Wasm.maxLocals})"
  let ⟨safe⟩ ← requireProof (p.body.scoped p.slots = true) "invalid plugin local access"
  let ⟨closed⟩ ← requireProof (p.body.exits = false) "break outside plugin scan"
  return ⟨p,rfl,rfl,rfl,locals,found,safe,closed,body.property,reader,h,valid,ts,cs,clock,length,space⟩

end Lorenz.Plugin
