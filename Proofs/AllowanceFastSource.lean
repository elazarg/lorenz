import Proofs.AllowanceSource
import Proofs.PayoutBatch

/-!
# The optimized payment grouping provider

Read both declarations from the candidate library. Only the producer
changes. The consumer must be the original checked provider, including
its prices.
-/
namespace Lorenz.Library.Allowance
open Named Lorenz.Stream Lorenz.Stream.Fold Scalar Payout.Batch

namespace Fast

def source := include_str "../examples/plugins/allowance-fast.lorlib"

def producer : Func := (embeddedStream source "groupPayments").get (by decide +kernel)
def consumer : Func := (embeddedStream source "reportAllowance").get (by decide +kernel)

def producerBody : Block := kernel_block (producer.body)

theorem producer_ok : embeddedStream source "groupPayments" = some producer :=
  (Option.some_get _).symm

theorem consumer_ok : embeddedStream source "reportAllowance" = some consumer :=
  (Option.some_get _).symm

theorem producer_eq : producer.readers = ["batch"] ∧ producer.params = ["control"] ∧
    producer.body = producerBody := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem consumer_eq : consumer = Allowance.consumer := by kernel_rfl

end Fast

/-- Both scans determine whether this key can produce a row. Only a
first occurrence needs the complete sum, so a duplicate can exit early. -/
def Inner (field : String) (body : Block) : Prop :=
  ∀ (batch : List Word) (f : Frame),
    f.stopped = false → f.env "cursor" = 0 → f.env field = 0 →
    f.env "first" = 1 → f.env "sum" = 0 →
    let t := exec [batch] (.scan (.each 0 "y") body) f
    t.env "first" = flag (firstAt (f.env "x") (f.env "position") 0 batch) ∧
    (t.env "first" = 1 → t.env "sum" = amount (f.env "x") batch) ∧
    t.sink = f.sink ∧ t.cursors = f.cursors ∧ t.stopped = false ∧
    ∀ k, k ∉ ["cursor","first",field,"sum","y"] → t.env k = f.env k

theorem batch_visit : Inner "same" (Payout.batchVisit false) := by
  intro batch f live cursor same first sum
  obtain ⟨eligible,total,stable⟩ :=
    Payout.Batch.batch_visit false batch [] f 0 live cursor same first sum
  exact ⟨eligible,fun _ => total (.inl rfl),stable⟩

end Lorenz.Library.Allowance
