import Lorenz.Plugin.Chain.Image
import Lorenz.Plugin.MemoryMeter

/-!
# Path costs for the two-pass wrapper

The wrapper pays the ordinary admission gates once. Each call consumes
all its arguments, so a helper starts with an empty operand stack. The
two calls do not overlap. Guest activation records are separate from
the structured labels counted by `Cost.control`.
-/
namespace Lorenz.Plugin.Chain.Image
open Wasm (Cost Word)

/-- One local.get per argument and the call itself, followed by the
helper's longest-reader computation. The latter needs two operands
and one label only when there is more than one reader. -/
def callFee (p : Plan) (args : List Nat) : Cost :=
  if p.readers ≤ 1 then ⟨args.length + 1, args.length, 0⟩
  else ⟨args.length + 1 + p.overhead, max args.length 2, 1⟩

variable (m : Image)

/-- The producer returns its flag and length with two local.gets.
The wrapper saves the length, then executes eqz and if on the flag. -/
def firstFee (g a : Cost) : Cost :=
  let start := appendCost g (callFee m.first m.firstArgs)
  appendCost (appendCost start a) ⟨5,2,1⟩

/-- An invalid intermediate executes a constant and a return. -/
def invalidFee (g a : Cost) : Cost :=
  appendCost (m.firstFee g a) Memory.ret

/-- The second pass receives the actual intermediate length. -/
def lastFee (g a b : Cost) : Cost :=
  appendCost (appendCost (m.firstFee g a) (callFee m.last m.lastArgs)) b

/-- The final helper settles exactly once. Neither implicit function
end adds an instruction. -/
def finishFee (g a b : Cost) (flag calls : Word) : Cost :=
  appendCost (m.lastFee g a b) (Memory.terminal flag calls)

end Lorenz.Plugin.Chain.Image
