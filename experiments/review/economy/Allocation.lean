import Std

/-! A client counts records from indivisible jobs. The probe checks
the correspondence with Lorenz executions at small stocks. This file
proves the allocation arithmetic for every stock size. -/
namespace Lorenz.Experiment.Allocation

structure Plan where
  a : Nat
  b : Nat
  c : Nat

def Plan.fits (p : Plan) (k : Nat) : Prop :=
  p.a + p.b ≤ k ∧ 2*p.a + 2*p.c ≤ 2*k ∧ p.b + p.c ≤ k

def Plan.records (p : Plan) : Nat := 3*p.a + 2*p.b + 2*p.c

def mix (k : Nat) : Plan := ⟨k - k/2, k/2, k/2⟩

theorem attainable (k : Nat) :
    (mix k).fits k ∧ (mix k).records = 7*k/2 := by
  simp only [Plan.fits, Plan.records, mix]
  omega

theorem optimal {p : Plan} {k : Nat} (h : p.fits k) :
    p.records ≤ 7*k/2 ∧ (p.records = 7*k/2 → p = mix k) := by
  cases p
  simp only [Plan.fits, Plan.records, mix, Plan.mk.injEq] at *
  omega

structure Prices where
  board : Nat
  chip : Nat
  call : Nat
  scale : Nat

/-- A common positive scale allows fractional prices. Ties are allowed.
Each job has k copies. A chosen copy must cover its price, an unchosen
copy must not be strictly profitable, and unused resources are free. -/
def supports (p : Plan) (k valueA : Nat) (r : Prices) : Prop :=
  0 < r.scale ∧ p.fits k ∧
  (p.a + p.b < k → r.board = 0) ∧ (2*p.a + 2*p.c < 2*k → r.chip = 0) ∧
  (p.b + p.c < k → r.call = 0) ∧
  (0 < p.a → r.board + 2*r.chip ≤ valueA*r.scale) ∧
  (0 < p.b → r.board + r.call ≤ 2*r.scale) ∧
  (0 < p.c → 2*r.chip + r.call ≤ 2*r.scale) ∧
  (p.a < k → valueA*r.scale ≤ r.board + 2*r.chip) ∧
  (p.b < k → 2*r.scale ≤ r.board + r.call) ∧
  (p.c < k → 2*r.scale ≤ 2*r.chip + r.call)

theorem odd (n : Nat) (r : Prices) : ¬ supports (mix (2*n+1)) (2*n+1) 3 r := by
  simp only [supports, Plan.fits, mix]
  omega

theorem even (n : Nat) : supports (mix (2*n)) (2*n) 3 ⟨6,3,2,4⟩ := by
  simp only [supports, Plan.fits, mix]
  omega

theorem larger_order (k : Nat) : supports ⟨k,0,0⟩ k 4 ⟨2,1,0,1⟩ := by
  simp [supports, Plan.fits]

end Lorenz.Experiment.Allocation
