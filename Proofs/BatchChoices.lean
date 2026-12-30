import Proofs.BatchAccount
import Proofs.AllowanceRows
import Proofs.AllowanceRowsOperations

/-!
# Selecting a checked implementation of the payment policy

An installation limit applies to the complete middle image. A request
grant applies to a single interaction across all three guests. Selecting
different images for different axes of that grant is unsound.
-/
namespace Lorenz.Library.Batch
open WithPolicy BatchOperations Scalar
open BatchForecast (Meter)
open Named.Next (Within)

inductive Choice where
  | rows | fast | original
  deriving DecidableEq, Repr

namespace Choice

def provider : Choice → Allowance.Policy
  | .rows => Allowance.Records.policy
  | .fast => Allowance.Fast.policy
  | .original => Allowance.policy

theorem monotone (c : Choice) : WithPolicy.Monotone c.provider := by
  intro a b h _
  cases c with
  | rows =>
    have k : a/2 ≤ b/2 := by omega
    have t := Nat.mul_le_mul (show 32*(a/2)+80 ≤ 32*(b/2)+80 by omega) k
    simp only [provider,Allowance.Records.policy,Within]
    omega
  | fast =>
    have t := Nat.mul_le_mul h (show 13*a+48 ≤ 13*b+48 by omega)
    simp only [provider,Allowance.Fast.policy,Within]
    omega
  | original =>
    have t := Nat.mul_le_mul h (show 21*a+48 ≤ 21*b+48 by omega)
    simp only [provider,Allowance.policy,Within]
    omega

def meter : (c : Choice) → Meter c.provider
  | .rows => ⟨rowPolicy,fun h => rowPolicy_mono h,
    by intro n h w; simp only [provider,Allowance.Records.policy]; exact rowPolicy_eq n h w,by decide⟩
  | .fast => ⟨fastPolicy,fun h => fastPolicy_mono h,
    by intro n h w; simp only [provider,Allowance.Fast.policy]; exact fastPolicy_eq n h w,by decide⟩
  | .original => ⟨policy,fun h => policy_mono h,
    by intro n h w; simp only [provider,Allowance.policy]; exact policy_eq n h w,by decide⟩

def account (c : Choice) := forecast c.meter

theorem all_inputs (c : Choice) (r : Request) (m : MemoryState) :
    (BatchMeter.WithPolicy.measure c.provider r m).bill.Fits
      {BatchMeter.WithPolicy.cap c.provider with ops := c.meter.ceiling 2560} :=
  c.meter.bounded (by cases c <;> decide) r m

theorem row_peak : Choice.rows.meter.ceiling 2560 = 3563335 := by decide

example : Choice.rows.account 12 3 = ⟨⟨2434,48,1⟩,⟨162,44,2⟩,9,4801⟩ := by decide


/-- The deployment limits here constrain the policy image. The request
grant pays for the entire worker including decode and append. -/
def Fits (target : Wasm.Bill) (grant : Account) (b d : Nat) (c : Choice) : Prop :=
  let q := c.account b d
  c.provider.cap.Fits target ∧ Within q.source grant.source ∧ Within q.owner grant.owner ∧
    q.calls ≤ grant.calls ∧ q.guestOps ≤ grant.guestOps

instance (t : Wasm.Bill) (g : Account) (b d : Nat) (c : Choice) :
    Decidable (Fits t g b d c) := by unfold Fits Within; infer_instance

private def candidates (t : Wasm.Bill) (g : Account) (b d : Nat) : List Choice :=
  [.rows,.fast,.original].filter (fun c => decide (Fits t g b d c))

private theorem candidate {t : Wasm.Bill} {g : Account} {b d : Nat} {c : Choice} :
    c ∈ candidates t g b d ↔ Fits t g b d c := by
  have all : c ∈ [Choice.rows,.fast,.original] := by cases c <;> simp
  simp only [candidates,List.mem_filter,all,decide_eq_true_eq,true_and]

/-- Minimize reserved guest operations among the complete feasible
plans. Ties retain the first candidate in the list. -/
def choose (t : Wasm.Bill) (g : Account) (b d : Nat) : Option Choice :=
  (candidates t g b d).minOn? (fun c => (c.account b d).guestOps)

variable {t : Wasm.Bill} {g : Account} {b d : Nat} {c : Choice}

theorem refused_iff : choose t g b d = none ↔ ∀ x, ¬Fits t g b d x := by
  rw [← Option.not_isSome_iff_eq_none,choose,List.isSome_minOn?_iff]
  constructor
  · intro h x paid
    exact h (List.ne_nil_of_mem (candidate.mpr paid))
  · intro h many
    obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ many
    exact h x (candidate.mp mem)

theorem optimal (ok : choose t g b d = some c) :
    Fits t g b d c ∧
    ∀ x, Fits t g b d x → (c.account b d).guestOps ≤ (x.account b d).guestOps := by
  unfold choose at ok
  refine ⟨candidate.mp (List.minOn?_mem ok),?_⟩
  intro x feasible
  have le := List.apply_get_minOn?_le_of_mem (f := fun y => (account y b d).guestOps)
    (candidate.mpr feasible)
  simpa [ok] using le

end Choice
end Lorenz.Library.Batch
