import Lorenz.Proof.Block
import Lorenz.Plugin.Publication
import Lorenz.Stream.Until

/-!
# The two checked streams of the allowance client

Extract the exported providers from the library itself. Closed equations
pin both sets of input names and bodies to their checked elaborations.
-/
namespace Lorenz.Library.Allowance
open Named Lorenz.Stream

def source := include_str "../examples/plugins/allowance.lorlib"

def producer : Func := (embeddedStream source "groupPayments").get (by decide +kernel)
def consumer : Func := (embeddedStream source "reportAllowance").get (by decide +kernel)

def producerBody : Block := kernel_block (producer.body)
def consumerBody : Block := kernel_block (consumer.body)

theorem producer_ok : embeddedStream source "groupPayments" = some producer :=
  (Option.some_get _).symm

theorem consumer_ok : embeddedStream source "reportAllowance" = some consumer :=
  (Option.some_get _).symm

theorem producer_eq : producer.readers = ["batch"] ∧ producer.params = ["control"] ∧
    producer.body = producerBody := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem consumer_eq : consumer.readers = ["rows"] ∧ consumer.params = [] ∧
    consumer.body = consumerBody := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

end Lorenz.Library.Allowance
