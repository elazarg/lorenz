import Lorenz.Proof.Block
import Lorenz.Plugin.Replay
import Lorenz.Plugin.Publication

/-! The two frozen providers of the fourth warehouse client, under
the same logical import name. Parse the entire graph in each case. -/
namespace Lorenz.Library.Booking
open Lorenz.Stream Plugin

def client := include_str "../experiments/review/booking/attempts/4/design/client.lor"

def fusedSource := include_str "../experiments/review/booking/attempts/4/design/bins.lorlib"

def separateSource := include_str "../experiments/review/booking/attempts/4/supply/swap.lorlib"

def source (provider : String) : Named.Source :=
  ⟨"client.lor", [("bins.lorlib",provider),("client.lor",client)]⟩

def fused := ((client? (source fusedSource)).get (by decide +kernel)).parsed
def separate := ((client? (source separateSource)).get (by decide +kernel)).parsed

def fusedBody : Block := kernel_block (fused.provider.body)
def separateBody : Block := kernel_block (separate.provider.body)

theorem fused_eq : fused.provider.readers = ["bins","holds"] ∧
    fused.provider.params = ["level"] ∧ fused.provider.body = fusedBody := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem separate_eq : separate.provider.readers = ["bins","holds"] ∧
    separate.provider.params = ["level"] ∧ separate.provider.body = separateBody := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem gates : fused.covers separate ∧ separate.covers fused := by decide +kernel

end Lorenz.Library.Booking
