import Lorenz.Plugin.DirectCode
import Lorenz.Plugin.GatePattern
import Lorenz.Wasm.DirectDecode

/-!
# Match the entire executable function

The comparison includes the import, signatures, memory, export, all
locals and instructions through the function's final delimiter.
-/
namespace Lorenz.Plugin
open Wasm Wasm.Direct

namespace DirectFinish

def check (i : Nat) (v : Word) : List Prefix.Op :=
  [.get i,.eqz,.cond false [.const v,.ret] []]

def address (p : Plan) := BitVec.ofNat 32 (4 * p.scratch)

def arguments (p : Plan) : List Prefix.Op :=
  [.const (address p), .get p.slots]

def reply : List Prefix.Op := [.cond false [.const 4,.ret] [],.const 3,.ret]

def code (p : Plan) : List Op :=
  lift (check p.result 1) ++ lift (check 4 2) ++ lift (arguments p) ++ [.call 0] ++ lift reply

end DirectFinish

namespace DirectPlan

def expected (p : Plan) : Direct.Function :=
  ⟨p.arity,p.locals,p.pages,lift (GateCode.code p) ++
    DirectBody.code p p.body p.first ++ DirectFinish.code p⟩

def Matches (p : Plan) (bytes : ByteArray) : Prop :=
  (Direct.decode bytes p.exportName).toOption = some (expected p)

instance (p : Plan) (bytes : ByteArray) : Decidable (Matches p bytes) :=
  inferInstanceAs (Decidable (_ = _))

end DirectPlan
end Lorenz.Plugin
