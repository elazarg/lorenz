import Lorenz.Block

/-!
# Amortized primitive prices

A step gate can use the mathematical potential of the input. The proof
also carries the logical length in the cell measure to cover overlap while
copying. Neither quantity is spendable credit. Every return must account for
the potential of the resulting owner so the bounds compose.
-/
namespace Lorenz.Static
open Store

variable {α β : Type}

private theorem from_stock {a b : Stock} {u : Usage} {paid width : Nat}
    (h : Amortized a b u paid width) :
    Funded a.phi b.phi u.steps (.ofGate paid 0) ∧
    Funded (a.phi + a.len) (b.phi + b.len) u.cells (.ofGate (3*width) 0) := by
  cases h
  simp only [Funded, Demand.ofGate]
  omega

theorem price_sound (op : Op α β) (a : α) (s n : Nat) (size : (inputSize op).size a ≤ n) :
    let r := sem op a s
    Covered (inputSize op) (outputSize op) a r (price n op) := by
  cases op
  case edit e =>
    have same := e.same a
    have charge := Nat.le_trans (e.paid a) (e.mono size)
    simp only [Account.totals, Account.Totals.mk.injEq] at same
    simp [sem, price, inputSize, outputSize, Covered, Funded, Usage.tick, Demand.ofGate,
      Demand.Le] <;> omega
  case request limit =>
    obtain ⟨b,x⟩ := a
    let w := min x.toNat limit
    have frame : (b.reserveUsage w s).frames = .zero := by
      simp only [Buffer.reserveUsage]
      split <;> (try split) <;> rfl
    have h := from_stock ((b.reserve_amortized w s).weaken
      (show 2 + 3*w ≤ 2 + 3*limit from by unfold w; omega) (Nat.min_le_right _ _))
    simp only [Covered, inputSize, outputSize, pair, wordSize, Nat.add_zero, sem, price]
    cases e : b.reserve (min x.toNat limit) s <;> rw [e] at h <;>
      exact ⟨h.1, h.2, by rw [frame]; exact .refl _⟩
  case splitQuota =>
    simp only [sem, Quota.split]
    split <;> simp [Covered, Funded, inputSize, outputSize, price, quotaSize, pair, wordSize, sum,
      Demand.Le, Usage.tick, splitCost, Demand.ofGate, Demand.zero]
  case pushWord =>
    obtain ⟨b,x⟩ := a
    have := b.fits
    simp only [sem, push]
    split <;> simp [Covered, Funded, inputSize, outputSize, price, bufferSize, Buffer.stock,
      Stock.ofSize, Demand.Le, Usage.tick, Demand.ofGate, Demand.zero, pair, wordSize] <;> omega
  case write =>
    simp [Covered, Funded, inputSize, outputSize, price, bufferSize, pendingSize, Buffer.stock,
      Pending.stock, Stock.ofSize, Demand.Le, Usage.zero, Demand.zero, pair, free, sem, write]
  case reserve w =>
    have frame : (a.reserveUsage w s).frames = .zero := by
      simp only [Buffer.reserveUsage]
      split <;> (try split) <;> rfl
    have h := from_stock (a.reserve_amortized w s)
    simp only [Covered, inputSize, outputSize, sem, price, frame]
    cases e : a.reserve w s <;> rw [e] at h <;> exact ⟨h.1, h.2, .refl _⟩
  case push =>
    have := a.fits
    simp only [sem, push]
    split <;> simp [Covered, Funded, inputSize, outputSize, price, bufferSize, Buffer.stock,
      Stock.ofSize, Demand.Le, Usage.tick, Demand.ofGate, Demand.zero] <;> omega
  case loanGate =>
    simp [sem, Buffer.spare, Covered, Funded, inputSize, outputSize, price,
      bufferSize, Buffer.stock, Stock.ofSize, Demand.Le, Demand.ofGate, Demand.zero]
    split <;> omega
  case testLen =>
    simp only [sem]
    split <;> simp [Covered, Funded, inputSize, outputSize, price, sum, Usage.tick,
      Demand.Le, Demand.ofGate, Demand.zero] <;> omega
  all_goals
    simp [Covered, Funded, inputSize, outputSize, price, sem, pair, unitSize, pendingSize, savedSize, quotaSize,
      bufferSize, Buffer.stock, Buffer.empty, Buffer.ofList, Buffer.cells, Pending.stock, Stock.ofSize,
      Pending.cancel, Pending.cancelUsage, Pending.finish, Pending.finishUsage, trim, Usage.tick,
      Usage.zero, allocate, release, Demand.Le, Demand.ofGate, Demand.zero] <;> omega

end Lorenz.Static
