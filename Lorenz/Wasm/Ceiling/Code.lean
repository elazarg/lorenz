import Lorenz.Wasm.Function

/-!
# Counting guest instructions in an ordinary Wasm export

Resolve void labels to instruction indices. Entering a block or loop
costs one instruction. A branch to a loop resumes after its opener.
The `end` delimiters have no cost and no indices.

Keep the i32 computations. Use arbitrary words for loads, global
reads, results of imports and the low 32 bits of i64 operations.
Only the stack effect matters for an opaque instruction. There are
no internal calls or indirect transfers in this instruction set.
-/
namespace Lorenz.Wasm.Ceiling

inductive Op where
  | const (value : Word)
  | get (i : Nat)
  | set (i : Nat)
  | tee (i : Nat)
  | eqz
  | bin (op : Bin)
  | select
  | block
  | loop
  | br (target : Nat)
  | brIf (target : Nat)
  | ret
  | opaqueOp (pops : Nat) (push : Bool)
  deriving DecidableEq, Repr

structure Entry where
  arity : Nat
  locals : Nat
  code : List Op
  deriving DecidableEq, Repr

end Lorenz.Wasm.Ceiling
