import Lorenz.Plugin.Layout
import Lorenz.Plugin.Lower
import Lorenz.Plugin.Optimize
import Lorenz.Plugin.Countdown
import Lorenz.Plugin.Unroll
import Lorenz.Plugin.GateEnv

/-! Resolve variables, budget formulas and memory layout once.
A prepared plan retains the evidence used to check submitted code. -/
namespace Lorenz.Plugin

/-- Hold the budgets and input lengths read-only. Cursors and the
output count and checkpoint are invisible to the stream. -/
def Code.scoped (readers slots : Nat) : Code → Bool
  | .skip | .stop => true
  | .set i e => decide (4 + readers ≤ i ∧ i < slots) && readsBelow slots e
  | .emit e | .finish e => readsBelow slots e
  | .update index old value hit =>
    decide (4 + readers ≤ old ∧ old < slots) && decide (4 + readers ≤ hit ∧ hit < slots) &&
      readsBelow slots index && readsBelow slots value
  | .seq a b => a.scoped readers slots && b.scoped readers slots
  | .branch t a b => readsBelow slots t && a.scoped readers slots && b.scoped readers slots
  | .probe r i e a b =>
    decide (r < readers ∧ 4 + readers ≤ i ∧ i < slots) && readsBelow slots e &&
      a.scoped readers slots && b.scoped readers slots
  | .loop t b => t.scoped readers slots && b.scoped readers slots

/-- A lowered loan allocates temporaries above all named slots. Reuse
them across call sites. The final scope check verifies every local read
and write, including after optimization. -/
private def Code.extent : Code → Nat
  | .set i _ => i+1
  | .probe _ i _ a b => max (i+1) (max a.extent b.extent)
  | .seq a b | .branch _ a b => max a.extent b.extent
  | .loop _ body => body.extent
  | _ => 0

structure Prepared (e : Entry) where
  plan : Plan
  dense : plan.placement = .dense
  readers : plan.readers = e.provider.readers.length
  arity : plan.arity = 4 + e.provider.readers.length + e.provider.params.length
  limit : plan.limit = e.limit
  caps : plan.caps = e.caps
  shape : e.caps = [] ∨ e.caps.length = plan.readers ∧ span e.caps = e.limit
  limit_fits : e.limit < 2^32
  slots : (names e.provider).length + 4 ≤ plan.slots
  regs : plan.arity ≤ plan.slots ∧ plan.locals ≤ Wasm.maxLocals
  result : slot (names e.provider) "$result" = some plan.result
  safe : plan.body.scoped plan.readers plan.slots = true
  closed : plan.body.exits = false
  code : ∃ base, lower (slot (names e.provider)) ((names e.provider).length + 4)
    e.provider.readers.length e.provider.body = .ok base ∧
    ∀ rs s, plan.body.eval rs s = base.eval rs s
  distinct : (e.provider.readers.map lengthToken ++ e.provider.params).Nodup
  time : workPrice plan e = some plan.steps
  space : roomPrice plan e = some plan.cells
  clock : Caps.maxCost e.provider e.caps e.limit + 4 < 2^32
  address : plan.scratch < 2^30
  memory : 0 < plan.pages ∧ plan.pages ≤ 65536 ∧
    plan.scratch + Caps.maxWidth e.provider e.caps e.limit ≤ plan.pages * 16384

private def requireProof (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def requireValue (v : Option α) (msg : String) : Except String {x // v = some x} :=
  match v with
  | none => .error msg
  | some x => .ok ⟨x,rfl⟩

/-- Recheck layout, prices and local access for the transformed body.
All other correctness arguments use evaluation equality below. -/
private def prepareWith (e : Entry) (transform : Code → Code)
    (sound : ∀ p rs s, (transform p).eval rs s = p.eval rs s) :
    Except String (Prepared e) := do
  let f := e.provider
  let keys := names f
  let ⟨valid⟩ ← requireProof ((f.readers.map lengthToken ++ f.params).Nodup) "duplicate parameter"
  let ⟨shape⟩ ← requireProof (e.caps = [] ∨ e.caps.length = f.readers.length ∧ span e.caps = e.limit)
    "invalid reader capacities"
  let ⟨fits⟩ ← requireProof (e.limit < 2^32) "input limit exceeds a 32-bit word"
  let scratch := Caps.base e.caps e.limit f.readers.length
  let ⟨length⟩ ← requireProof (scratch < 2^30) "input region exceeds the 32-bit address space"
  let ⟨clock⟩ ← requireProof (Caps.maxCost f e.caps e.limit + 4 < 2^32) "step budget exceeds a 32-bit word"
  let total := scratch + Caps.maxWidth f e.caps e.limit
  let pages := max 1 ((total + 16383) / 16384)
  let ⟨space⟩ ← requireProof (0 < pages ∧ pages ≤ 65536 ∧ total ≤ pages * 16384)
    "input and scratch exceed the 32-bit address space"
  let ⟨result,found⟩ ← requireValue (slot keys "$result") "missing plugin result"
  let body ← match ok : lower (slot keys) (keys.length + 4) f.readers.length f.body with
    | .error msg => throw msg
    | .ok p => pure (⟨p,ok⟩ : {p // lower (slot keys) (keys.length + 4) f.readers.length f.body = .ok p})
  let layout : Plan :=
    ⟨f.readers.length,4+f.readers.length+f.params.length,max (keys.length+4) body.val.extent,
     result,e.limit,pages,
     .const 0,.const 0,transform body.val,.dense,e.caps⟩
  let ⟨steps,ts⟩ ← requireValue (workPrice layout e)
    "plugin step gate exceeds the expression size or depth limit"
  let ⟨cells,cs⟩ ← requireValue (roomPrice layout e)
    "plugin width gate exceeds the expression size or depth limit"
  let p := { layout with steps, cells }
  let ⟨locals⟩ ← requireProof (p.arity ≤ p.slots ∧ p.locals ≤ Wasm.maxLocals)
    s!"plugin requires {p.locals} locals (maximum {Wasm.maxLocals})"
  let ⟨safe⟩ ← requireProof (p.body.scoped p.readers p.slots = true) "invalid plugin local access"
  let ⟨closed⟩ ← requireProof (p.body.exits = false) "break outside plugin scan"
  return ⟨p,rfl,rfl,rfl,rfl,rfl,shape,fits,Nat.le_max_left ..,locals,found,safe,closed,⟨body.val,body.property,sound body.val⟩,
    valid,ts,cs,clock,length,space⟩

def prepare (e : Entry) : Except String (Prepared e) :=
  prepareWith e id (fun _ _ _ => rfl)

def prepareOptimized (e : Entry) : Except String (Prepared e) :=
  prepareWith e Code.optimize Code.optimize_correct

def preparePredicated (e : Entry) : Except String (Prepared e) :=
  prepareWith e (fun p => p.optimize.predicate) fun p rs s =>
    (p.optimize.predicate_correct rs s).trans (p.optimize_correct rs s)

def prepareCountdown (e : Entry) : Except String (Prepared e) :=
  prepareWith e (fun p => p.countdown.optimize) fun p rs s =>
    (p.countdown.optimize_correct rs s).trans (p.countdown_correct rs s)

def prepareUnrolled (e : Entry) : Except String (Prepared e) :=
  prepareWith e (fun p => p.countdown.optimize.unroll) fun p rs s =>
    (p.countdown.optimize.unroll_correct rs s).trans
      ((p.countdown.optimize_correct rs s).trans (p.countdown_correct rs s))

private def hasCountdown : Stream.Block → Bool
  | .step (.countDown _) => true
  | .seq a b | .branch _ a b => hasCountdown a || hasCountdown b
  | .scan _ b => hasCountdown b
  | _ => false

private def hasLiteral : Stream.Block → Bool
  | .scan (.times _) (.seq (.step (.countDown _)) b) => hasLiteral b
  | .scan (.times n) b => (n = 0 || (2 ≤ n && n ≤ 8)) || hasLiteral b
  | .scan _ b => hasLiteral b
  | .seq a b | .branch _ a b => hasLiteral a || hasLiteral b
  | _ => false

/-- Generation and independent replay admit the same implementations.
Only consider repeated-loop variants when a stage contains a candidate. -/
def implementations (baseline : Bool) (body : Stream.Block) :
    List ((e : Entry) → Except String (Prepared e)) :=
  if baseline then [prepare] else
  let common := [prepare,prepareOptimized,preparePredicated]
  let counted := if hasCountdown body then common ++ [prepareCountdown] else common
  if hasLiteral body then counted ++ [prepareUnrolled] else counted

end Lorenz.Plugin
