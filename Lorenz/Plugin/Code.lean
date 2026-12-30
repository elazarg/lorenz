import Lorenz.Plugin.Input

/-!
# Instructions for a single pass over immutable inputs

Local numbers refer to the WebAssembly function. A scan restarts from
the beginning of its input, even when nested. The sink tracks pending output,
the last checkpoint and the largest prefix written so far.
-/
namespace Lorenz.Plugin

/-- A loop can write the same local arbitrarily often. Keep only its
latest value and fall back to the immutable arguments on a miss. -/
structure State where
  params : Wasm.Env
  sink : Stream.Sink := .empty
  locals : Std.HashMap Nat Wasm.Word := {}
  stopped : Bool := false

def State.output (s : State) : List Wasm.Word := s.sink.data

def State.env (s : State) (i : Nat) : Wasm.Word :=
  match s.locals[i]? with
  | some v => v
  | none => s.params i

def State.write (s : State) (i : Nat) (w : Wasm.Word) : State :=
  {s with locals := s.locals.insert i w}

@[simp] theorem State.write_env (s : State) (i : Nat) (w : Wasm.Word) :
    (s.write i w).env = Wasm.store s.env i w := by
  funext j
  by_cases h : j = i
  · subst j
    simp [write,env,Wasm.store]
  · simp [write,env,Wasm.store,Std.HashMap.getElem?_insert,h,Ne.symm h]

@[simp] theorem State.output_env (s : State) (out : Stream.Sink) :
    {s with sink := out}.env = s.env := rfl

@[simp] theorem State.stopped_env (s : State) (flag : Bool) :
    {s with stopped := flag}.env = s.env := rfl

def initial (rs : Stream.Readers) (args : List Wasm.Word)
    (steps cells frames calls : Wasm.Word) : State :=
  { params := Scalar.values (arguments (sizes rs) args steps cells frames calls) }

@[simp] theorem initial_env (rs : Stream.Readers) (args : List Wasm.Word)
    (steps cells frames calls : Wasm.Word) :
    (initial rs args steps cells frames calls).env =
      Scalar.values (arguments (sizes rs) args steps cells frames calls) := by
  funext i
  simp [initial,State.env]

/-- The two unread suffixes of an input traversal. -/
abbrev Tails := List Wasm.Word × List Wasm.Word

/-- Logical cursor protocol of one loop. The merge comparison binds two
temporary heads. Only the chosen item is visible in the body. -/
inductive Traversal where
  | each (reader i : Nat)
  | zip (a b x y : Nat)
  | merge (a b x y : Nat) (prefer : Wasm.Expr) (item : Nat)
  | times (n : Nat)
  | down (n i : Nat)
  deriving DecidableEq, Repr

namespace Traversal

def inputs (rs : Stream.Readers) : Traversal → Tails
  | .each r _ => (Stream.readAt rs r, [])
  | .zip a b .. | .merge a b .. => (Stream.readAt rs a, Stream.readAt rs b)
  | .times _ | .down .. => ([],[])

def count (t : Traversal) (a b : Nat) : Nat :=
  match t with
  | .each .. => a
  | .zip .. => min a b
  | .merge .. => a + b
  | .times n | .down n _ => n

def trips (len : Nat → Nat) : Traversal → Nat
  | .each r _ => len r
  | .zip a b .. => min (len a) (len b)
  | .merge a b .. => len a + len b
  | .times n | .down n _ => n

def visits (t : Traversal) (rs : Stream.Readers) : Nat :=
  let u := t.inputs rs
  t.count u.1.length u.2.length

/-- A countdown samples one unsigned local and never exceeds its
static ceiling. The private cursor survives writes to the binding. -/
def clamp (w : Wasm.Env) (n : Nat) : Traversal → Nat
  | .down _ i => min n (w i).toNat
  | _ => n

def fuel (rs : Stream.Readers) (s : State) (t : Traversal) :=
  t.clamp s.env (t.visits rs)

theorem fuel_le (t : Traversal) (rs : Stream.Readers) (s : State) :
    t.fuel rs s ≤ t.visits rs := by
  cases t <;> simp [fuel,clamp,Nat.min_le_left]

def temps : Traversal → Nat
  | .merge .. => 4
  | .zip .. => 2
  | _ => 1

def advance (t : Traversal) (rest : Tails) (s : State) (remaining : Nat) :
    Option (Tails × State) :=
  let l := rest.1
  let r := rest.2
  match t with
  | .each _ i => some ((l.tail,[]),s.write i (l.headD 0))
  | .zip _ _ x y => some ((l.tail,r.tail),(s.write x (l.headD 0)).write y (r.headD 0))
  | .merge _ _ x y prefer item => do
    let left := ((l.tail,r),s.write item (l.headD 0))
    let right := ((l,r.tail),s.write item (r.headD 0))
    if r.isEmpty then return left
    if l.isEmpty then return right
    let env := Wasm.store (Wasm.store s.env x (l.headD 0)) y (r.headD 0)
    let pick ← prefer.eval env
    return if pick = 0 then right else left
  | .times _ => some (rest,s)
  | .down _ i => some (rest,s.write i (BitVec.ofNat 32 remaining))

end Traversal

inductive Code where
  | skip
  | stop
  | set (i : Nat) (e : Wasm.Expr)
  | emit (e : Wasm.Expr)
  | finish (e : Wasm.Expr)
  /-- Bind one pending word and optionally replace it. Only a hit
  binds the old value and runs the replacement expression. -/
  | update (index : Wasm.Expr) (old : Nat) (value : Option Wasm.Expr) (hit : Nat)
  | seq (first second : Code)
  | branch (test : Wasm.Expr) (yes no : Code)
  | probe (reader i : Nat) (index : Wasm.Expr) (yes no : Code)
  | loop (t : Traversal) (body : Code)
  deriving DecidableEq, Repr

abbrev Code.scan (reader i : Nat) (body : Code) := Code.loop (.each reader i) body

/-- A checkpoint local guards pending writes and records segment boundaries. -/
def Code.needsMark : Code → Bool
  | .skip | .stop | .set .. | .emit .. => false
  | .finish .. | .update .. => true
  | .seq a b | .branch _ a b | .probe _ _ _ a b => a.needsMark || b.needsMark
  | .loop _ b => b.needsMark

/-- An exit in a nested scan ends that scan alone. -/
def Code.exits : Code → Bool
  | .stop => true
  | .seq a b | .branch _ a b | .probe _ _ _ a b => a.exits || b.exits
  | .skip | .set .. | .emit .. | .finish .. | .update .. | .loop .. => false

/-- Fuel measures the number of visits, independently of the changing
position of either head. A stop exits this loop alone. -/
def visits (t : Traversal) (body : State → Option State) :
    Nat → Tails → State → Option State
  | 0, _, s => some s
  | k+1, rest, s => do
    let (next,u) ← t.advance rest s k
    let v ← body u
    if v.stopped then return {v with stopped := false}
    visits t body k next v

def Code.eval (rs : Stream.Readers) : Code → State → Option State
  | .skip, s => some s
  | .stop, s => some { s with stopped := true }
  | .set i e, s => (e.eval s.env).map (s.write i)
  | .emit e, s => (e.eval s.env).map fun v => {s with sink := s.sink.push v}
  | .finish e, s => (e.eval s.env).map fun v => {s with sink := s.sink.finish v}
  | .update index old value hit, s => do
    let k ← index.eval s.env
    match s.sink.pending? k.toNat with
    | none => return s.write hit 0
    | some w =>
      let t := s.write old w
      let some value := value | return t.write hit 1
      let v ← value.eval t.env
      return ({t with sink := s.sink.put k.toNat v} : State).write hit 1
  | .seq a b, s => (a.eval rs s).bind fun t =>
    if t.stopped then some t else b.eval rs t
  | .branch t y n, s => do
    if (← t.eval s.env) = 0 then n.eval rs s else y.eval rs s
  | .probe reader i e y n, s => do
    let k ← e.eval s.env
    match (Stream.readAt rs reader)[k.toNat]? with
    | some v => y.eval rs (s.write i v)
    | none => n.eval rs s
  | .loop t b, s => visits t (b.eval rs) (t.fuel rs s) (t.inputs rs) s

end Lorenz.Plugin
