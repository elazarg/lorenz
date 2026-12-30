import Proofs.AllowanceSlotsBytes
import Proofs.AllowanceOperationPaths

/-!
# Guest operations for the two running totals

An update avoids the inner scan on a repeated payee in either slot.
The length-only quote must still allow for the branch that scans
the whole batch.
-/
namespace Lorenz.Library.BatchOperations
open Plugin Scalar OperationPaths
open Allowance.Slots (pricedFirst pipeline certificate)

def slotPolicy (n : Nat) := 51*(n/2)*(n/2) + 226*(n/2) + 180

theorem slotPolicy_mono {m n : Nat} (h : m ≤ n) : slotPolicy m ≤ slotPolicy n :=
  OperationPaths.mono 226 180 h

private def grouping (r : Nat) : Paths :=
  let fallback := seq (seq (flat 4) (scan r (flat 42))) (flat 29)
  let second := seq (flat 0) (test 4 (flat 25) fallback)
  let fresh := seq (flat 0) (test 4 (flat 29) second)
  let first := seq (flat 0) (test 4 (flat 25) fresh)
  seq (flat 11) (test 2 first (flat 31))

private theorem grouping_fee (r : Nat) : grouping r = flat (76 + 51*r) := by
  simp only [grouping,scan_flat,seq_flat,test_flat]
  congr 1
  omega

/-- Kernel reduction identifies the paths of this image. Its gate
costs 75 operations, initialization six and the result test three. -/
private theorem ceiling : ∀ (n : Nat) (args : List Word),
    ((Allowance.spec.forRequest pipeline [n] args).meter {}
      (certificate.boundAt [n] args)).ops = metered pricedFirst 75 6 3 grouping n args := by
  kernel_rfl

/-- The ceiling holds whether the caller supplies the control word
at quote time or leaves it unknown. -/
theorem slotPolicy_for (n : Nat) (h : n ≤ 512) (args : List Word) :
    ((Allowance.spec.forRequest pipeline [n] args).meter {}
      (certificate.boundAt [n] args)).ops = slotPolicy n := by
  rw [ceiling]
  obtain ⟨provider,_,_,_,_,_,_,_,front,_⟩ := Allowance.Slots.signature
  refine metered_eq grouping_fee n h args front ?_ ?_
  · rw [(Allowance.Slots.prices n).1]
  · rw [provider,Allowance.Slots.producer_eq.2.2]
    simp [Allowance.Slots.producerBody,Stream.Block.priceAt,Stream.Scan.allowance,
      Stream.Act.count,Nat.mul_comm]

theorem slotPolicy_eq (n : Nat) (h : n ≤ 512) (control : Word) :
    ((Allowance.spec.forRequest pipeline [n] [control]).meter {}
      (certificate.boundAt [n] [control])).ops = slotPolicy n :=
  slotPolicy_for n h [control]

theorem slotPolicy_all_eq (n : Nat) (h : n ≤ 512) :
    ((Allowance.spec.forRequest pipeline [n] []).meter {}
      (certificate.boundAt [n] [])).ops = slotPolicy n :=
  slotPolicy_for n h []

end Lorenz.Library.BatchOperations
