import Proofs.BatchChoices
import Proofs.AllowanceSlots
import Proofs.AllowanceSlotsOperations

/-!
# Reserving a worker with two running totals

A repeated payment to either of the first two payees saves a scan.
The forecast sees only the wire length and must allow for distinct keys.
Compare complete accounts including the decoder, owner and append stage.
-/
namespace Lorenz.Library.Batch
open WithPolicy BatchOperations
open BatchForecast (Meter)
open Named.Next (Within)

/-- When only the policy's step and operation rates change, both increments
enter the combined account at the largest possible decoded length.
A decoder-only wire excludes both increments. -/
theorem WithPolicy.forecast_delta {p q : Allowance.Policy} (u : Meter p) (v : Meter q)
    (b d steps ops : Nat)
    (price : q.rate (maxDecoded b) =
      let a := p.rate (maxDecoded b)
      {a with steps := a.steps + steps})
    (metered : v.ops (maxDecoded b) = u.ops (maxDecoded b) + ops) :
    forecast v b d =
      let a := forecast u b d
      if b ≤ 2560 then
        {a with
          source := {a.source with steps := a.source.steps + steps}
          guestOps := a.guestOps + ops}
      else a := by
  have cost {r : Allowance.Policy} (w : Meter r) :
      w.atLength b = if b ≤ 2560 then
        decode b + w.ops (maxDecoded b) + BatchOperations.audit (maxReport b)
      else if b ≤ 13104 then decode b else 0 := rfl
  by_cases h : b ≤ 2560
  · simp only [forecast,cost,ite_eq_left h,WithPolicy.envelope,Quotes.total,price,metered,
      Nat.add_left_comm,Nat.add_comm]
  · simp only [forecast,cost,ite_eq_right h]

namespace Slots

def meter : Meter Allowance.Slots.policy :=
  ⟨slotPolicy,fun h => slotPolicy_mono h,
    by intro n h w; simp only [Allowance.Slots.policy]; exact slotPolicy_eq n h w,by decide +kernel⟩

def account := forecast meter

theorem all_inputs (r : Request) (m : MemoryState) :
    (BatchMeter.WithPolicy.measure Allowance.Slots.policy r m).bill.Fits
      {BatchMeter.WithPolicy.cap Allowance.Slots.policy with ops := meter.ceiling 2560} :=
  meter.bounded (by decide +kernel) r m

theorem price_delta (n : Nat) :
    Allowance.Slots.policy.rate n =
      let q := Allowance.Records.policy.rate n
      {q with steps := q.steps + 13*(n/2)} := by
  simp only [Allowance.Slots.policy,Allowance.Records.policy,Budget.mk.injEq,Nat.add_mul,and_true]
  omega

theorem ops_delta (n : Nat) : slotPolicy n = rowPolicy n + (14*(n/2) + 8) := by
  unfold slotPolicy rowPolicy
  omega

theorem monotone : Monotone Allowance.Slots.policy := by
  intro a b le bound
  have h := Choice.monotone .rows le bound
  change Within (Allowance.Records.policy.rate a) (Allowance.Records.policy.rate b) at h
  rw [price_delta,price_delta]
  simp only [Within] at *
  omega

/-- The slot forecast adds steps and guest operations whenever the policy
could run. All other resource dimensions agree. -/
theorem delta (b d : Nat) :
    account b d =
      let a := Choice.rows.account b d
      let r := maxGroups b
      if b ≤ 2560 then
        {a with
          source := {a.source with steps := a.source.steps + 13*r}
          guestOps := a.guestOps + (14*r + 8)}
      else a :=
  forecast_delta Choice.rows.meter meter b d (13*maxGroups b) (14*maxGroups b + 8)
    (price_delta _) (ops_delta _)

theorem peak : meter.ceiling 2560 = 3566927 := by decide +kernel

example : account 12 3 = ⟨⟨2512,48,1⟩,⟨162,44,2⟩,9,4893⟩ := by decide +kernel

/-- The row image fits both the installation bill and the request account
of the slot image. -/
theorem dominated (b d : Nat) :
    Choice.Fits Allowance.Slots.policy.cap (account b d) b d .rows := by
  refine ⟨by decide +kernel,?_⟩
  rw [delta]
  split <;> simp only [Within] <;> omega

/-- Any grant that could select the slot image also admits the row image.
The existing selector therefore reserves at most the slot forecast's
guest operations, even if it chooses a different policy. -/
theorem selectable {t : Wasm.Bill} {g : Account} {b d : Nat}
    (image : Allowance.Slots.policy.cap.Fits t)
    (source : Within (account b d).source g.source)
    (owner : Within (account b d).owner g.owner)
    (calls : (account b d).calls ≤ g.calls)
    (ops : (account b d).guestOps ≤ g.guestOps) :
    ∃ c, Choice.choose t g b d = some c ∧ Choice.Fits t g b d c ∧
      (c.account b d).guestOps ≤ (account b d).guestOps := by
  have h := dominated b d
  have rows : Choice.Fits t g b d .rows := by
    simp only [Choice.Fits,Wasm.Bill.Fits,Within] at *
    omega
  cases pick : Choice.choose t g b d with
  | none => exact False.elim (Choice.refused_iff.mp pick _ rows)
  | some c =>
    obtain ⟨fit,best⟩ := Choice.optimal pick
    exact ⟨c,rfl,fit,Nat.le_trans (best _ rows) h.2.2.2.2⟩

end Slots
end Lorenz.Library.Batch
