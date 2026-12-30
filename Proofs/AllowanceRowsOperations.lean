import Proofs.AllowanceRowsBytes
import Proofs.AllowanceOperationPaths

/-!
# Guest operations for fixed-width allowance records

Every two input words pay for one more record. The quote uses the same
number of complete records on odd inputs, even though the producer
rejects an incomplete batch before doing any scans.
-/
namespace Lorenz.Library.BatchOperations
open Plugin Scalar OperationPaths
open Allowance.Records (pricedFirst pipeline certificate)

def rowPolicy (n : Nat) := 51*(n/2)*(n/2) + 212*(n/2) + 172

theorem rowPolicy_mono {m n : Nat} (h : m ≤ n) : rowPolicy m ≤ rowPolicy n :=
  OperationPaths.mono 212 172 h

private def grouping (r : Nat) : Paths :=
  seq (seq (flat 15) (scan r (flat 42))) (flat 29)

private theorem grouping_fee (r : Nat) : grouping r = flat (62 + 51*r) := by
  simp only [grouping,scan_flat,seq_flat]
  congr 1
  omega

/-- Kernel reduction identifies the paths of this image. Its gate
costs 67 operations, initialization four and the result test five. -/
private theorem ceiling : ∀ (n : Nat) (args : List Word),
    ((Allowance.spec.forRequest pipeline [n] args).meter {}
      (certificate.boundAt [n] args)).ops = metered pricedFirst 67 4 5 grouping n args := by
  kernel_rfl

/-- The ceiling holds whether the caller supplies the control word
at quote time or leaves it unknown. -/
theorem rowPolicy_for (n : Nat) (h : n ≤ 512) (args : List Word) :
    ((Allowance.spec.forRequest pipeline [n] args).meter {}
      (certificate.boundAt [n] args)).ops = rowPolicy n := by
  rw [ceiling]
  obtain ⟨provider,_,_,_,_,_,_,_,front,_⟩ := Allowance.Records.signature
  refine metered_eq grouping_fee n h args front ?_ ?_
  · rw [(Allowance.Records.prices n).1]
  · rw [provider,Allowance.Records.producer_eq.2.2]
    simp [Allowance.Records.producerBody,Stream.Block.priceAt,Stream.Scan.allowance,
      Stream.Act.count,Nat.mul_comm]

theorem rowPolicy_eq (n : Nat) (h : n ≤ 512) (control : Word) :
    ((Allowance.spec.forRequest pipeline [n] [control]).meter {}
      (certificate.boundAt [n] [control])).ops = rowPolicy n :=
  rowPolicy_for n h [control]

theorem rowPolicy_all_eq (n : Nat) (h : n ≤ 512) :
    ((Allowance.spec.forRequest pipeline [n] []).meter {}
      (certificate.boundAt [n] [])).ops = rowPolicy n :=
  rowPolicy_for n h []

end Lorenz.Library.BatchOperations
