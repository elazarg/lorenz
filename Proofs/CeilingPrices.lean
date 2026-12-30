import Proofs.CeilingExamples
import Lorenz.Wasm.Ceiling.Settlement

/-!
# Reserve by length on the same deployment bytes

These hand-written schedules hold for every prefix in the model,
including malformed inputs and arbitrary import replies. The initial
length is a parameter of the proof even if the guest reuses local 0.
See experiments/compiler/ceilings/quotes.mjs for the reservation comparison.
-/
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace Lorenz.Wasm.Ceiling

namespace DecodeFrame

/-- The two terminator words leave at most n − 2 payload words. -/
def price (n : Nat) := 76 + 31 * (n - 2)

private def priceBody : Entry := wasm_entry image

private def points (n : Nat) : Map := [
  ⟨70,
    fun e => (e 6).toNat ≤ (n - 2) ∧
      (e 5).toNat < (e 6).toNat,
    fun e => 15 + 31 * (n - 2) - (31 * (e 5).toNat)⟩]

theorem byLength : Priced image 4096 price := by
  refine ⟨priceBody, by decide +kernel, ?_⟩
  price_paths points with price depth 70

end DecodeFrame

namespace OrderStock

/-- The public length counts words. Each complete order occupies three. -/
def price (n : Nat) := 2147 + 1854 * (n / 3)

private def priceBody : Entry := wasm_entry image

private def points (n : Nat) : Map := [
  ⟨68,
    fun e => (e 5).toNat ≤ 128 ∧
      (e 8).toNat ≤ (n / 3) ∧
      (e 0).toNat ≤ ((3 * (e 8).toNat) + 2) ∧
      0 < (e 3).toNat,
    fun e => 31 + 1854 * (n / 3) + 16 * (e 3).toNat⟩,
  ⟨98,
    fun e => (e 5).toNat ≤ 128 ∧
      (e 8).toNat ≤ (n / 3) ∧
      (e 2).toNat < (e 8).toNat,
    fun e => 17 + 1854 * (n / 3) - (1854 * (e 2).toNat)⟩,
  ⟨138,
    fun e => (e 5).toNat ≤ 128 ∧
      (e 8).toNat ≤ (n / 3) ∧
      0 < (e 1).toNat ∧
      (e 2).toNat < (e 8).toNat,
    fun e => 39 + 1854 * (n / 3) + 14 * (e 1).toNat - (1854 + 1854 * (e 2).toNat)⟩]

theorem byLength : Priced image 9600 price := by
  refine ⟨priceBody, by decide +kernel, ?_⟩
  price_paths points with price depth 84

end OrderStock

namespace BatchPayments

/-- Allow up to m inspections per payment in a batch of m pairs. -/
def price (n : Nat) := 113 + 103 * (n / 2) + 16 * ((n / 2) * (n / 2))

private def priceBody : Entry := wasm_entry image

private def points (n : Nat) : Map := [
  ⟨52,
    fun e => (e 7).toNat ≤ (n / 2) ∧
      0 < (e 1).toNat ∧
      0 < (e 7).toNat,
    fun e => 63 + 86 * (n / 2) + 16 * ((n / 2) * (n / 2)) + 17 * (e 1).toNat⟩,
  ⟨81,
    fun e => (e 7).toNat ≤ (n / 2) ∧
      (e 2).toNat ≤ ((e 10).toNat + 1) ∧
      (e 10).toNat < (e 7).toNat,
    fun e => 51 + 86 * (n / 2) + 16 * ((n / 2) * (n / 2)) -
      (32 * (e 10).toNat + 16 * ((n / 2) * (e 10).toNat))⟩,
  ⟨116,
    fun e => (e 7).toNat ≤ (n / 2) ∧
      (e 2).toNat ≤ ((e 10).toNat + 1) ∧
      (e 1).toNat < (e 2).toNat ∧
      (e 10).toNat < (e 7).toNat,
    fun e => 32 + 86 * (n / 2) + 16 * ((n / 2) * (n / 2)) -
      (16 * (e 1).toNat + 32 * (e 10).toNat + 16 * ((n / 2) * (e 10).toNat))⟩,
  ⟨216,
    fun e => (e 2).toNat ≤ (n / 2) ∧
      0 < (e 1).toNat ∧
      0 < (e 2).toNat,
    fun e => 20 + 25 * (n / 2) + 29 * (e 1).toNat⟩,
  ⟨254,
    fun e => 0 < (e 1).toNat,
    fun e => 15 + 25 * (e 1).toNat⟩]

theorem byLength : Priced image 512 price := by
  refine ⟨priceBody, by decide +kernel, ?_⟩
  price_paths points with price depth 97

end BatchPayments

/-- A caller may use the original deployment bound without maintaining
a second proof of the loop balances. -/
theorem BatchPayments.deployment : Certified BatchPayments.image 512 1075057 := by
  apply BatchPayments.byLength.weaken (n := 512) (Nat.le_refl _)
  intro n h
  have small : n / 2 ≤ 256 := by omega
  have := Nat.mul_le_mul small small
  unfold BatchPayments.price
  omega

end Lorenz.Wasm.Ceiling
