import Proofs.BatchSwap
import Proofs.BatchBudget

/-!
# What a byte-length reservation buys after a swap

Only the policy's step tariff changes. Derive a sufficient grant by
forecasting its input before the decoder runs. A second option is to
pay the exact policy price once the decoder has released its payload.
-/
namespace Lorenz.Library.Batch.Swap
open Scalar
open Plugin (allowance)
open Named.Next (Within)

def envelope (b : Nat) : Quotes :=
  let n := maxDecoded b
  { Batch.envelope b with
    policy := ⟨n * (13*n + 48) + 41 + 4 * min 256 (2*n / 3),5*n,1⟩ }

def quotes (r : Request) (x : Receipt) : Quotes :=
  { Batch.quotes r x with
    policy := if x.initial.report.isSome then
      Allowance.Fast.pipeline.quote [(x.initial.decoded.getD []).length] [r.input.control]
      else ⟨0,0,0⟩ }

theorem saving (b : Nat) :
    (envelope b).total.steps + 8 * maxDecoded b * maxDecoded b =
      (Batch.envelope b).total.steps := by
  have h := Allowance.Fast.saving (maxDecoded b) 0
  simp only [Allowance.price,Allowance.Fast.price] at h
  simp only [envelope,Batch.envelope,Quotes.total]
  omega

theorem paid (r : Request) (m : MemoryState) (fuel : Word) {b : Nat}
    (wire : r.input.wire.length ≤ b)
    (before : Within (Batch.envelope b).policy r.input.policy.budget)
    (after : Within (envelope b).policy
      (allowance fuel r.input.policy.cells r.input.policy.frames)) :
    ∀ xs, Reaches r m xs → Allowance.Funded xs.length r.input.policy.budget ∧
      Allowance.Fast.Funded xs.length (allowance fuel r.input.policy.cells r.input.policy.frames) := by
  rintro xs ⟨decoded,limit⟩
  have le := Nat.le_min.mpr ⟨limit,(lengths r m wire).decoded decoded⟩
  change xs.length ≤ maxDecoded b at le
  have old := Nat.mul_le_mul le (show 21*xs.length + 48 ≤ 21*maxDecoded b + 48 by omega)
  have new := Nat.mul_le_mul le (show 13*xs.length + 48 ≤ 13*maxDecoded b + 48 by omega)
  simp only [Allowance.Funded,Allowance.Fast.Funded,envelope,Batch.envelope,Within] at *
  omega

/-- A smaller policy tariff suffices for the same delivery, credit
bound and owner behavior. This includes branches that stop before the
policy or never reach the owner. -/
theorem budget (r : Request) (m : MemoryState) (fuel : Word) {b : Nat}
    (wire : r.input.wire.length ≤ b)
    (enough : ∀ xs, Reaches r m xs → Allowance.Funded xs.length r.input.policy.budget ∧
      Allowance.Fast.Funded xs.length (allowance fuel r.input.policy.cells r.input.policy.frames)) :
    let x := run r m fuel
    let q := quotes r x
    x.spent ≤ min r.input.calls.toNat (maxCalls b) ∧
      q.Covered (envelope b) ∧ Within q.total (envelope b).total := by
  rw [replacement r m fuel enough]
  have h := Batch.quotes_le r m wire
  have cap : (quotes r (Batch.run r m)).Covered (envelope b) := by
    refine ⟨h.1,?_,h.2.2⟩
    simp only [quotes,envelope]
    split
    · rename_i active
      obtain ⟨xs,seen,le⟩ := (lengths r m wire).policy active
      have work := Nat.mul_le_mul le (show 13*xs.length + 48 ≤ 13*maxDecoded b + 48 by omega)
      rw [seen,Option.getD_some,Allowance.Fast.price]
      simp only [Within]
      omega
    · simp [Within]
  exact ⟨spent_le r m wire,cap,cap.total⟩

end Lorenz.Library.Batch.Swap
