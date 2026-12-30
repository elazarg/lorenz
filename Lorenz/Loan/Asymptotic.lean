import Lorenz.Loan.Bound

/-!
# Asymptotic growth of a symbolic bound

Capped lengths eventually become constants. Nonnegative coefficients prevent
cancellation. A nonzero formula therefore
has the order of its largest monomial, comparing the power of n first.
This classification concerns the formula itself. A program it bounds may
use less work. At n = 0 the formula 1+n is positive while its leading term
vanishes, so callers still need the original formula for concrete prices.
-/

namespace Lorenz.Loan

/-- The zero function or the class of n^power * bits(n)^logPower.
The positive constants form the class `term 0 0`. -/
inductive Growth where
  | zero
  | term (power logPower : Nat)
  deriving Repr, DecidableEq

namespace Growth

def eval (g : Growth) (n : Nat) : Nat :=
  match g with
  | .zero => 0
  | .term p q => n ^ p * bits n ^ q

private def lt : Growth → Growth → Prop
  | .zero, .term .. => True
  | .term p q, .term r s => p < r ∨ (p = r ∧ q < s)
  | _, _ => False

instance : LT Growth := ⟨lt⟩

instance (a b : Growth) : Decidable (a < b) := by
  change Decidable (lt a b)
  cases a <;> cases b <;> simp only [lt] <;> infer_instance

def join (a b : Growth) : Growth := if a < b then b else a

def mul : Growth → Growth → Growth
  | .term p q, .term r s => .term (p + r) (q + s)
  | _, _ => .zero

private theorem mul_eval (a b : Growth) (n : Nat) :
    (a.mul b).eval n = a.eval n * b.eval n := by
  cases a <;> cases b <;> simp [mul, eval, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

private theorem bit_pos {n : Nat} (pos : 0 < n) : 0 < bits n := by
  simp [bits, Nat.ne_of_gt pos]

/-- Split log₂ n into p+1 groups of m bits. The first p groups cover
(2^m)^p. The remaining group eventually absorbs any constant factor. -/
private theorem polylog (c p : Nat) : ∃ N, ∀ n ≥ N, c * bits n ^ p < n := by
  let d := p + 1
  let a := c * d ^ p
  refine ⟨2 ^ (a * d), fun n hn => ?_⟩
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn)
  let m := n.log2 / d
  have hd : 0 < d := Nat.succ_pos _
  have low : a ≤ m := (Nat.le_div_iff_mul_le hd).mpr ((Nat.le_log2 nz).mpr hn)
  have high : bits n ≤ d * 2 ^ m := by
    rw [bits, ite_eq_right nz]
    exact Nat.le_trans (Nat.lt_mul_div_succ n.log2 hd)
      (Nat.mul_le_mul_left d Nat.lt_two_pow_self)
  calc
    c * bits n ^ p ≤ c * (d * 2 ^ m) ^ p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = a * (2 ^ m) ^ p := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ < 2 ^ m * (2 ^ m) ^ p :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt low Nat.lt_two_pow_self)
        (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = 2 ^ (m * d) := by rw [Nat.pow_mul, Nat.pow_succ']
    _ ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
    _ ≤ n := Nat.log2_self_le nz

private theorem separates {a b : Growth} (h : a < b) (c : Nat) :
    ∃ N, ∀ n ≥ N, c * a.eval n < b.eval n := by
  change lt a b at h
  cases a <;> cases b <;> simp only [lt] at h
  · refine ⟨1, fun n hn => ?_⟩
    rw [eval, Nat.mul_zero, eval]
    exact Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos (bit_pos hn))
  rename_i p q r s
  rcases h with smaller | ⟨rfl,smaller⟩
  · obtain ⟨N,small⟩ := polylog c q
    refine ⟨max 1 N, fun n hn => ?_⟩
    obtain ⟨pos,large⟩ := Nat.max_le.mp hn
    simp only [eval]
    calc
      c * (n ^ p * bits n ^ q) = n ^ p * (c * bits n ^ q) := Nat.mul_left_comm ..
      _ < n ^ p * n := Nat.mul_lt_mul_of_pos_left (small n large) (Nat.pow_pos pos)
      _ ≤ n ^ r := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right pos smaller
      _ ≤ n ^ r * bits n ^ s := Nat.le_mul_of_pos_right _ (Nat.pow_pos (bit_pos pos))
  · refine ⟨2 ^ c, fun n hn => ?_⟩
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn
    have small : c < bits n := by
      rw [bits, ite_eq_right (Nat.ne_of_gt pos)]
      exact Nat.lt_succ_of_le ((Nat.le_log2 (Nat.ne_of_gt pos)).mpr hn)
    simp only [eval]
    calc
      c * (n ^ p * bits n ^ q) = (n ^ p * bits n ^ q) * c := Nat.mul_comm ..
      _ < (n ^ p * bits n ^ q) * bits n := Nat.mul_lt_mul_of_pos_left small
        (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos (bit_pos pos)))
      _ ≤ n ^ p * bits n ^ s := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bit_pos pos) smaller)

private theorem join_eval (a b : Growth) :
    ∃ N, ∀ n ≥ N, (a.join b).eval n = max (a.eval n) (b.eval n) := by
  unfold join
  split
  · rename_i h
    obtain ⟨N,small⟩ := separates h 1
    refine ⟨N, fun n hn => (Nat.max_eq_right ?_).symm⟩
    simpa only [Nat.one_mul] using Nat.le_of_lt (small n hn)
  · rename_i h
    by_cases eq : a = b
    · exact ⟨0, fun _ _ => by simp [eq]⟩
    have smaller : b < a := by
      change ¬lt a b at h
      change lt b a
      cases a <;> cases b <;> simp [lt] at * <;> omega
    obtain ⟨N,small⟩ := separates smaller 1
    refine ⟨N, fun n hn => (Nat.max_eq_left ?_).symm⟩
    simpa only [Nat.one_mul] using Nat.le_of_lt (small n hn)

/-- Multiplying the argument by two increases the monomial by at
most a class-dependent constant. -/
theorem doubling (g : Growth) :
    ∃ K : Nat, 0 < K ∧ ∀ n, g.eval (2*n) ≤ K * g.eval n := by
  cases g with
  | zero => exact ⟨1,by decide,fun _ => Nat.le_refl _⟩
  | term p q =>
    refine ⟨2^p * 2^q, Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),fun n => ?_⟩
    have depth : bits (2*n) ≤ 2 * bits n := by
      by_cases h : n = 0
      · simp [h,bits]
      · rw [bits,bits,ite_eq_right (show 2*n ≠ 0 by omega),ite_eq_right h,Nat.log2_two_mul h]
        omega
    simp only [eval]
    calc
      _ ≤ (2*n)^p * (2 * bits n)^q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left depth _)
      _ = _ := by rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_mul_mul_comm]

end Growth

namespace Bound

/-- One traversal, without expanding products into polynomials.
A zero factor annihilates the entire product. -/
def growth : Bound → Growth
  | .lit 0 | .capped 0 | .rows 0 => .zero
  | .lit (_ + 1) | .capped (_ + 1) => .term 0 0
  | .size | .rows (_ + 1) => .term 1 0
  | .depth => .term 0 1
  | .add a b | .join a b => a.growth.join b.growth
  | .mul a b => a.growth.mul b.growth

/-- Exact Θ classification. One integer scales both inequalities so a
complete-record count can grow linearly at a fractional rate. -/
theorem growth_spec (b : Bound) :
    ∃ C N : Nat, 0 < C ∧ ∀ n ≥ N, b.growth.eval n ≤ C * b.eval n ∧ b.eval n ≤ C * b.growth.eval n := by
  induction b with
  | lit k | capped k =>
    cases k with
    | zero => exact ⟨1,0,by decide,fun _ _ => by simp [growth, Growth.eval, eval]⟩
    | succ k => exact ⟨k+1,k+1,Nat.succ_pos _,fun _ h => by
        simp [growth, Growth.eval, eval, Nat.min_eq_right h]
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  | size | depth => exact ⟨1,0,by decide,fun _ _ => by simp [growth, Growth.eval, eval]⟩
  | rows d =>
    cases d with
    | zero => exact ⟨1,0,by decide,fun _ _ => by simp [growth,Growth.eval,eval]⟩
    | succ k =>
      let d := k+1
      have pos : 0 < d := Nat.succ_pos _
      refine ⟨d+d,d,by omega,fun n large => ?_⟩
      have one : 1 ≤ n / d := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
      have enough := Nat.mul_le_mul_left d one
      rw [Nat.mul_one] at enough
      simp only [growth,Growth.eval,eval,Nat.pow_one,Nat.pow_zero,Nat.mul_one]
      constructor
      · change n ≤ (d+d) * (n / d)
        rw [Nat.add_mul]
        have := Nat.div_add_mod n d
        have := Nat.mod_lt n pos
        omega
      · exact Nat.le_trans (Nat.div_le_self ..) (Nat.le_mul_of_pos_left _ (by omega))
  | mul a b ha hb =>
    obtain ⟨A,M,posA,ha⟩ := ha
    obtain ⟨B,N,posB,hb⟩ := hb
    refine ⟨A * B,max M N,Nat.mul_pos posA posB,fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := ha n (Nat.max_le.mp hn).1
    obtain ⟨lo',hi'⟩ := hb n (Nat.max_le.mp hn).2
    rw [growth, Growth.mul_eval, eval]
    constructor
    · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul lo lo'
    · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul hi hi'
  | add a b ha hb | join a b ha hb =>
    obtain ⟨A,M,posA,ha⟩ := ha
    obtain ⟨B,N,_,hb⟩ := hb
    obtain ⟨K,eq⟩ := Growth.join_eval a.growth b.growth
    refine ⟨A+B,max K (max M N),Nat.add_pos_left posA _,fun n hn => ?_⟩
    obtain ⟨cut,both⟩ := Nat.max_le.mp hn
    obtain ⟨lo,hi⟩ := ha n (Nat.max_le.mp both).1
    obtain ⟨lo',hi'⟩ := hb n (Nat.max_le.mp both).2
    have left := Nat.mul_le_mul_left A (Nat.le_max_left (a.growth.eval n) (b.growth.eval n))
    have right := Nat.mul_le_mul_left B (Nat.le_max_right (a.growth.eval n) (b.growth.eval n))
    rw [growth, eq n cut, eval]
    constructor
    · exact Nat.max_le.mpr ⟨Nat.le_trans lo (Nat.mul_le_mul (Nat.le_add_right ..) (by omega)),
        Nat.le_trans lo' (Nat.mul_le_mul (Nat.le_add_left ..) (by omega))⟩
    · rw [Nat.add_mul]
      omega

/-- Fixed additive headroom leaves the class unchanged. This also
covers a bill that shifts only some of its terms, such as s + q(s+k). -/
theorem growth_between (b : Bound) {f : Nat → Nat} (k : Nat)
    (lo : ∀ n, b.eval n ≤ f n) (hi : ∀ n, f n ≤ b.eval (n+k)) :
    ∃ C N : Nat, 0 < C ∧ ∀ n ≥ N, b.growth.eval n ≤ C * f n ∧ f n ≤ C * b.growth.eval n := by
  obtain ⟨A,M,apos,ha⟩ := b.growth_spec
  obtain ⟨K,kpos,hk⟩ := b.growth.doubling
  refine ⟨A*K,max M k,Nat.mul_pos apos kpos,fun n hn => ?_⟩
  refine ⟨Nat.le_trans (ha n (by omega)).1
    (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ kpos) (lo n)),?_⟩
  calc
    _ ≤ b.eval (n+k) := hi n
    _ ≤ b.eval (2*n) := b.mono (by omega)
    _ ≤ A * b.growth.eval (2*n) := (ha _ (by omega)).2
    _ ≤ A * (K * b.growth.eval n) := Nat.mul_le_mul_left _ (hk n)
    _ = _ := (Nat.mul_assoc ..).symm

/-- Every fixed multiple of a formula with smaller growth is eventually
strictly below the larger formula. -/
theorem growth_lt {a b : Bound} (h : a.growth < b.growth) (c : Nat) :
    ∃ N, ∀ n ≥ N, c * a.eval n < b.eval n := by
  obtain ⟨A,M,_,ha⟩ := a.growth_spec
  obtain ⟨B,N,_,hb⟩ := b.growth_spec
  obtain ⟨K,small⟩ := Growth.separates h (B * (c * A))
  refine ⟨max K (max M N), fun n hn => ?_⟩
  obtain ⟨cut,both⟩ := Nat.max_le.mp hn
  have hi := Nat.mul_le_mul_left B (Nat.mul_le_mul_left c (ha n (Nat.max_le.mp both).1).2)
  rw [← Nat.mul_assoc c, ← Nat.mul_assoc B (c * A)] at hi
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (small n cut) (hb n (Nat.max_le.mp both).2).1))

/-- Zero growth means the formula vanishes even before the eventual cut. -/
theorem growth_eq_zero (b : Bound) : b.growth = .zero ↔ ∀ n, b.eval n = 0 := by
  obtain ⟨C,N,_,bound⟩ := b.growth_spec
  constructor
  · intro h n
    have hi := (bound (max N n) (Nat.le_max_left ..)).2
    rw [h, Growth.eval, Nat.mul_zero] at hi
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (b.mono (Nat.le_max_right ..)) hi)
  · intro h
    cases eq : b.growth with
    | zero => rfl
    | term p q =>
      have lo := (bound (N+1) (Nat.le_succ _)).1
      rw [eq, h, Nat.mul_zero, Growth.eval] at lo
      have pos := Nat.succ_pos N
      exact False.elim (Nat.not_le_of_gt
        (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos (Growth.bit_pos pos))) lo)

end Bound
end Lorenz.Loan
