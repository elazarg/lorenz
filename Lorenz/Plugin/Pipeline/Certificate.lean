import Lorenz.Plugin.Pipeline.Ceiling
import Lorenz.Plugin.Pipeline.Read
import Lorenz.Plugin.Lookup.Meter

/-!
# One certificate for the sequence of private calls

The gate and at most one helper are live at any instant. The guest
reserves a single fixed memory including the alternating buffers.
-/
namespace Lorenz.Plugin.Pipeline

private def need (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

/-- Keep the shortest assignment prefix covering every local mentioned
by the step price. Later assignments can wait for a successful test. -/
private def inputs : Wasm.Expr → Nat
  | .const _ => 0
  | .get i => i+1
  | .eqz x => inputs x
  | .bin _ x y => max (inputs x) (inputs y)
  | .select x y z | .branch x y z => max (inputs x) (max (inputs y) (inputs z))

private def schedule (delay : Bool) (arity : Nat) (xs : List Wasm.Expr) (steps : Wasm.Expr) :
    {b : Batches // b.all = xs ∧
      (b.late = [] ∨ readsBelow (arity + b.early.length) steps = true)} :=
  if !delay || xs.isEmpty then ⟨⟨xs,[]⟩,by simp [Batches.all],Or.inl rfl⟩ else
  let k := inputs steps - arity
  if ok : readsBelow (arity + (xs.take k).length) steps = true then
    ⟨⟨xs.take k,xs.drop k⟩,List.take_append_drop k xs,Or.inr ok⟩
  else ⟨⟨xs,[]⟩,by simp [Batches.all],Or.inl rfl⟩

/-- Compute each schedule once for all the helper combinations. -/
structure Pricing (c : Pipeline) where
  share : Bool
  delay : Bool
  schedule : Option Schedule
  ran : c.prices share = schedule

def pricing (c : Pipeline) (share : Bool) : Pricing c := ⟨share,true,c.prices share,rfl⟩

/-- Preserve the inline reference when possible. A route whose expanded
price exceeds the expression limit can still use the shared reference. -/
def schedules (c : Pipeline) (baseline : Bool) : List (Pricing c) :=
  let original := pricing c false
  if original.schedule.isNone then [pricing c true]
  else if baseline then [original]
  else
    let shared := pricing c true
    if shared.schedule.any (fun s => !s.saves.isEmpty) then [original,shared] else [original]

def prepareWith {c : Pipeline} (pr : Pricing c) (code : Lowered c) :
    Except String (Prepared c) := do
  let ⟨sized⟩ ← need c.Sized "inconsistent intermediate reader limit"
  let ⟨_⟩ ← need (c.arity + 2 ≤ Wasm.maxLocals) "too many combined plugin parameters"
  let ⟨clock⟩ ← need (c.work < 2^32) "combined step budget exceeds a 32-bit word"
  let ⟨address⟩ ← need (c.second < 2^30) "combined inputs and intermediate exceed the address space"
  let ⟨space⟩ ← need (c.pages ≤ 65536 ∧ c.footprint ≤ c.pages * 16384)
    "combined inputs and scratch exceed the address space"
  match fees : pr.schedule with
  | none => throw "combined plugin prices exceed expression size or depth limits"
  | some ⟨saves,time,cells⟩ =>
    let ⟨limit⟩ ← need (c.arity + saves.length + 2 ≤ Wasm.maxLocals)
      "too many combined plugin price locals"
    let ⟨batches,eq,ready⟩ := schedule pr.delay c.arity saves time
    return ⟨code,batches,time,cells,pr.share,by rw [eq]; exact pr.ran.trans fees,ready,
      sized,clock,address,space,by rw [eq]; exact limit⟩

def prepare {c : Pipeline} (code : Lowered c) : Except String (Prepared c) :=
  let first := pricing c false
  prepareWith (if first.schedule.isSome then first else pricing c true) code

def readFor (ports : Ports) (lookup : Option Lookup.Spec) : Image → ByteArray → Except String Unit :=
  match lookup with
  | none => readPorts ports
  | some s => readLookup ports s

def charge (ports : Ports) (lookup : Option Lookup.Spec) : Wasm.Cost → Wasm.Cost :=
  match lookup with
  | none => ports.meter
  | some s => s.meter ports

structure Certificate (c : Pipeline) (bytes : ByteArray) (ports : Ports := {})
    (lookup : Option Lookup.Spec := none) extends Prepared c where
  parsed : readFor ports lookup toPrepared.image bytes = .ok ()

theorem Certificate.parsedPorts {c bytes ports} (a : Certificate c bytes ports) :
    readPorts ports a.image bytes = .ok () := a.parsed

theorem Certificate.parsedLookup {c bytes ports s} (a : Certificate c bytes ports (some s)) :
    readLookup ports s a.image bytes = .ok () := a.parsed

theorem Certificate.decoded {c : Pipeline} {bytes : ByteArray} (a : Certificate c bytes) :
    read a.image bytes = .ok () := a.parsedPorts

def certifyPorts {c : Pipeline} (ports : Ports) (a : Prepared c) (bytes : ByteArray)
    (lookup : Option Lookup.Spec := none) : Except String (Certificate c bytes ports lookup) :=
  if bytes.size > Wasm.maxModuleBytes then .error "WebAssembly module too large" else
  match ok : readFor ports lookup a.image bytes with
  | .error why => .error why
  | .ok () => .ok ⟨a,ok⟩

def certify {c : Pipeline} (a : Prepared c) (bytes : ByteArray) :
    Except String (Certificate c bytes) := certifyPorts {} a bytes

def Certificate.bill {c : Pipeline} {bytes : ByteArray} {ports : Ports}
    {lookup} (a : Certificate c bytes ports lookup) : Wasm.Bill :=
  ⟨charge ports lookup a.bound,a.image.gate.locals + a.image.route.locals,c.pages,bytes.size⟩

end Lorenz.Plugin.Pipeline
