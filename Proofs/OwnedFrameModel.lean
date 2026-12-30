import Proofs.Frames

/-! The checked owning export, its data result and its four call receipts.
The input is already live. All prices here include dispatch and exclude input staging. -/
namespace Lorenz.Library.OwnedFrame
open Named Store

def source : Named.Source :=
  ⟨"frame.lorlib", [("../../lib/framing.lorlib", Frames.encoderSource),
    ("frame.lorlib", include_str "../examples/owners/frame.lorlib")]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def frame := vproc "frame" from source

def program : Prog Op (Buffer × Unit) (Sum Buffer Buffer × Unit) :=
  (frame.api.bind frame.provider frame.accepted).code

def result (xs : List Word) (free : Nat) : Sum Buffer Buffer :=
  let m := xs.length + xs.count 0 + 2
  if m ≤ 4096 ∧ m + 1 ≤ free then .inl (.ofList (Frames.frame xs))
  else .inr (.ofList xs)

/-- The first attempt holds an empty output owner and a saved word.
The retry can spend that word's cell. In the last arm both requests refused,
so the final copy gate has unused credit. -/
def charge (n z free : Nat) : Usage :=
  let m := n + z + 2
  let draw := 31 + 17*n + 5*z
  if 4096 < m then
    ⟨.ofGate (26 + 16*n + 4*z) 0, .ofGate 2 2, ⟨2,0⟩⟩
  else if m + 2 ≤ free then
    ⟨.ofGate draw 0, .ofGate (m+2) (n+2), ⟨2,0⟩⟩
  else if m + 1 ≤ free then
    ⟨.ofGate (42 + 25*n + 7*z) 0, .ofGate (m+1) (n+1), ⟨2,0⟩⟩
  else
    ⟨.ofGate draw (m-1), .ofGate 2 2, ⟨2,0⟩⟩

end Lorenz.Library.OwnedFrame
