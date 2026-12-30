import Lorenz.Plugin.Delivery.Protocol
import Lorenz.Plugin.Certificate

/-!
# Cost of continuing a refused publication

The ordinary meter includes the first call and its two final return
instructions. Each additional split uses a get, constant, comparison
and conditional. Each further attempt uses two arguments, call and
conditional. No continuation needs a deeper stack. For a host abort
the charge conservatively includes completion of the terminal check.
-/
namespace Lorenz.Plugin.Delivery
open Wasm (Word Cost)

def primary (ports : Ports) (host : Host) (xs : List Word) :=
  host ports.first xs == .accept

/-- The host argument describes the recorded replies. Replaying an
attempt here never performs another external operation. -/
def continueMeter (ports : Ports) (calls : Word) (host : Host) (result : Option Outcome × Cost) :
    Option Receipt × Cost :=
  match result with
  | (none,c) => (none,c)
  | (some first,c) =>
    let r := resume ports first calls.toNat host
    (some r,{c with ops := c.ops + r.extraOps})

theorem continueMeter_ok (ports : Ports) (pub : Publication) (calls : Word)
    (host : Host) (cost : Cost) :
    continueMeter ports calls host (some (pub.finish calls.toNat (primary ports host)), cost) =
      (some (finish ports pub calls.toNat host),
        {cost with ops := cost.ops + (finish ports pub calls.toNat host).extraOps}) := by
  unfold continueMeter primary
  simp only [resume_finish]

theorem cost_le (ports : Ports) (pub : Publication) (calls : Word) (host : Host)
    {a b : Cost} (h : a.Le b) :
    ({a with ops := a.ops + (finish ports pub calls.toNat host).extraOps} : Cost).Le
      (ports.meter b) :=
  ⟨Nat.add_le_add h.1 (extraOps_le ..),h.2⟩

end Lorenz.Plugin.Delivery
