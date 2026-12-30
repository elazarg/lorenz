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

inductive Code where
  | skip
  | stop
  | set (i : Nat) (e : Wasm.Expr)
  | emit (e : Wasm.Expr)
  | finish (e : Wasm.Expr)
  | seq (first second : Code)
  | branch (test : Wasm.Expr) (yes no : Code)
  | probe (reader i : Nat) (index : Wasm.Expr) (yes no : Code)
  | scan (reader i : Nat) (body : Code)
  deriving DecidableEq, Repr

/-- Reserve a checkpoint local only for a pass that can finish a segment. -/
def Code.needsMark : Code → Bool
  | .skip | .stop | .set .. | .emit .. => false
  | .finish .. => true
  | .seq a b | .branch _ a b | .probe _ _ _ a b => a.needsMark || b.needsMark
  | .scan _ _ b => b.needsMark

/-- An exit in a nested scan ends that scan alone. -/
def Code.exits : Code → Bool
  | .stop => true
  | .seq a b | .branch _ a b | .probe _ _ _ a b => a.exits || b.exits
  | .skip | .set .. | .emit .. | .finish .. | .scan .. => false

def visits (i : Nat) (body : State → Option State) :
    List Wasm.Word → State → Option State
  | [], s => some s
  | x :: xs, s => (body (s.write i x)).bind fun t =>
    if t.stopped then some { t with stopped := false } else visits i body xs t

def Code.eval (rs : Stream.Readers) : Code → State → Option State
  | .skip, s => some s
  | .stop, s => some { s with stopped := true }
  | .set i e, s => (e.eval s.env).map (s.write i)
  | .emit e, s => (e.eval s.env).map fun v => {s with sink := s.sink.push v}
  | .finish e, s => (e.eval s.env).map fun v => {s with sink := s.sink.finish v}
  | .seq a b, s => (a.eval rs s).bind fun t =>
    if t.stopped then some t else b.eval rs t
  | .branch t y n, s => do
    if (← t.eval s.env) = 0 then n.eval rs s else y.eval rs s
  | .probe reader i e y n, s => do
    let k ← e.eval s.env
    match (Stream.readAt rs reader)[k.toNat]? with
    | some v => y.eval rs (s.write i v)
    | none => n.eval rs s
  | .scan reader i body, s => visits i (body.eval rs) (Stream.readAt rs reader) s

end Lorenz.Plugin
