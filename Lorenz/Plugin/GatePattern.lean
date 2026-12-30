import Lorenz.Wasm.PrefixDecode
import Lorenz.Plugin.Packing
import Lorenz.Plugin.Ports
import Lorenz.Plugin.Saves

/-!
# Admission instructions expected for a direct plugin

The independent prefix decoder sees only the bytes, export name and
outer instruction count. Compare its output with this expansion of the
plan. `GateCode.code_run` proves that executing the expansion gives
the gate decision, local state, instruction count and peaks.
-/
namespace Lorenz.Plugin.GateCode
open Wasm Wasm.Prefix

/-- The two control arms return values, leaving the stack unchanged
below the result. Count only instructions in the arm actually taken. -/
def larger (top i : Nat) :=
  Expr.branch (.bin .lt (.get top) (.get i)) (.get i) (.get top)

def maxima (top : Nat) : List Nat → List Op
  | [] => []
  | i::is => (expr (larger top i) ++ [.set top]) ++ maxima top is

def slots (p : Plan) := (List.range p.readers).map lenSlot

def longest (p : Plan) : List Op :=
  if p.readers ≤ 1 then []
  else [.get 0,.set p.top] ++ maxima p.top (slots p).tail

def above (slot n : Nat) :=
  Expr.bin .gt (.get slot) (.const (BitVec.ofNat 32 n))

def tests : List Nat → List Nat → List Op
  | i::is, c::cs => (expr (above i c) ++ [.bin .bor]) ++ tests is cs
  | _, _ => []

/-- A zero-result block with an early return. Label instructions cost
one operation even when the branch skips both the constant and return. -/
def reject : List Op := [.cond false [.const 0,.ret] []]

def input (p : Plan) : List Op :=
  longest p ++ expr (above p.top p.limit) ++ tests (slots p) p.caps ++ reject

def save (slot : Nat) : List Expr → List Op
  | [] => []
  | e :: rest => (expr e ++ [.set slot]) ++ save (slot+1) rest

def price (i : Nat) (e : Expr) :=
  expr (.bin .lt (.get i) e) ++ reject

def frames := expr (.eqz (.get 3)) ++ reject

def code (p : Plan) (saves : Batches := {}) : List Op :=
  input p ++ save p.arity saves.early ++ price 1 p.steps ++
    save (p.arity + saves.early.length) saves.late ++ price 2 p.cells ++ frames

def checked (p : Plan) (bytes : ByteArray) (k : Packing := .words) (ports : Ports := {}) :=
  (Prefix.decode bytes (k.exportName p) (code p).length).toOption =
    some ⟨ports.names,p.arity,p.locals,k.pages p,code p⟩

instance (p : Plan) (bytes : ByteArray) (k : Packing) (ports : Ports) :
    Decidable (checked p bytes k ports) := by
  unfold checked
  infer_instance

end Lorenz.Plugin.GateCode
