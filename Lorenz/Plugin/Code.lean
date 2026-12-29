import Lorenz.Wasm.Function
import Lorenz.Stream.Sink

/-!
# Instructions for a single pass over an immutable input

Local numbers refer to the WebAssembly function. A scan restarts from
the beginning of the input, even when nested. The sink tracks pending output,
the last checkpoint and the largest prefix written so far.
-/
namespace Lorenz.Plugin

/-- A loop can write the same local arbitrarily often. Keep only its
latest value and fall back to the immutable arguments on a miss. -/
structure State where
  params : Wasm.Env
  sink : Stream.Sink := .empty
  locals : Std.HashMap Nat Wasm.Word := {}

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

inductive Code where
  | skip
  | set (i : Nat) (e : Wasm.Expr)
  | emit (e : Wasm.Expr)
  | finish (e : Wasm.Expr)
  | seq (first second : Code)
  | branch (test : Wasm.Expr) (yes no : Code)
  | scan (i : Nat) (body : Code)
  deriving DecidableEq, Repr

/-- Reserve a checkpoint local only for a pass that can finish a segment. -/
def Code.needsMark : Code → Bool
  | .skip | .set .. | .emit .. => false
  | .finish .. => true
  | .seq a b | .branch _ a b => a.needsMark || b.needsMark
  | .scan _ b => b.needsMark

def visits (i : Nat) (body : State → Option State) :
    List Wasm.Word → State → Option State
  | [], s => some s
  | x :: xs, s => (body (s.write i x)).bind (visits i body xs)

def Code.eval (xs : List Wasm.Word) : Code → State → Option State
  | .skip, s => some s
  | .set i e, s => (e.eval s.env).map (s.write i)
  | .emit e, s => (e.eval s.env).map fun v => {s with sink := s.sink.push v}
  | .finish e, s => (e.eval s.env).map fun v => {s with sink := s.sink.finish v}
  | .seq a b, s => (a.eval xs s).bind (b.eval xs)
  | .branch t y n, s => do
    if (← t.eval s.env) = 0 then n.eval xs s else y.eval xs s
  | .scan i body, s => visits i (body.eval xs) xs s

end Lorenz.Plugin
