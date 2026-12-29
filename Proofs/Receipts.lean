import Lorenz.Proof.Client
import Proofs.Stock
import Proofs.Worker

/-!
# A client of two independently priced libraries

Check the exact Lorenz texts. The independent expected header fixes the
claim even if a later edit to the pool weakens its own declaration.
-/
namespace Lorenz.Library.Receipts
open Named Store

def source : Source :=
  ⟨"receipts.lor", [("stock.lorlib", Stock.source),
    ("../quotas/worker.lorlib", Worker.source),
    ("receipts.lor", include_str "../examples/stock/receipts.lor")]⟩

def permitted : Spending := [("Boards",3), ("Chips",5), ("Calls",4)]

def expected : Claim :=
  ⟨⟨120,25,1⟩, .exact [[17,17]], [("Boards",.exact 2), ("Chips",.exact 4), ("Calls",.exact 2)]⟩

def delivery : Verify.Observation := .suffix [[17,17]]

/-- Every implementation meeting the signatures must fit, charge exactly
these amounts and end with the two receipts. The selected providers must
additionally drop no other buffers. -/
theorem certified : ∃ x : source.Client, Source.Guarantees x permitted expected delivery := by
  apply Source.checkPool_sound
  decide +kernel

def tighter : Verify.Goal := { expected.goal with steps := 85 }

/-- A cheaper linked price. Eight is the least threshold that works
with 85 steps, one frame, both receipts and all three payment goals. -/
theorem minimum {x : source.Client} (cert : Source.Guarantees x permitted expected delivery)
    (n : Nat) : 8 ≤ n ↔ ∀ s ≥ n, Verify.Holds x.parsed.block.code tighter s := by
  have ok : source.checkMinimum tighter (some 8) = true := by decide +kernel
  simpa using Source.minimum_iff cert.loaded ok n

end Lorenz.Library.Receipts
