import Init

/-!
# Input-dependent growth of an owning block

A width bounds the extra slots beyond a block's fixed growth. The next
block sees both contributions. The cap limits the size of coefficients
even when each visit can double the logical size.
-/
namespace Lorenz.Static

structure Width where
  cap : Nat
  rate : Nat
  offset : Nat
  deriving Repr, DecidableEq

namespace Width

def eval (x : Width) (s : Nat) : Nat := min x.cap (x.rate * s + x.offset)

def zero : Width := ⟨0,0,0⟩

@[simp] theorem eval_zero (s : Nat) : zero.eval s = 0 := rfl

theorem eval_le_cap (x : Width) (s : Nat) : x.eval s ≤ x.cap := Nat.min_le_left ..

theorem eval_le_line (x : Width) (s : Nat) : x.eval s ≤ x.rate * s + x.offset :=
  Nat.min_le_right ..

theorem mono (x : Width) {s t : Nat} (h : s ≤ t) : x.eval s ≤ x.eval t := by
  have := Nat.mul_le_mul_left x.rate h
  unfold eval
  omega

/-- At size zero only the offset matters. At a positive size, a rate
at least as large as the cap already reaches the cap. -/
def clamp (cap rate offset : Nat) : Width := ⟨cap,min cap rate,min cap offset⟩

@[simp] theorem eval_clamp (cap rate offset s : Nat) :
    (clamp cap rate offset).eval s = min cap (rate*s + offset) := by
  simp only [eval,clamp]
  by_cases h : cap ≤ rate
  · rw [Nat.min_eq_left h]
    cases s with
    | zero => simp
    | succ s =>
      simp only [Nat.mul_succ]
      omega
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
    omega

/-- Substitute the upper size after the first block into the second line. -/
def seq (x y : Width) (fixed : Nat) : Width :=
  clamp (x.cap + y.cap) (x.rate + y.rate * (1 + x.rate))
    (x.offset + y.rate * (fixed + x.offset) + y.offset)

theorem eval_seq (x y : Width) (fixed s : Nat) :
    x.eval s + y.eval (s + fixed + x.eval s) ≤ (x.seq y fixed).eval s := by
  rw [seq,eval_clamp]
  refine Nat.le_min.mpr ⟨Nat.add_le_add (x.eval_le_cap _) (y.eval_le_cap _),?_⟩
  have h := x.eval_le_line s
  have hy := y.mono (Nat.add_le_add_left h (s + fixed))
  refine Nat.le_trans (Nat.add_le_add h (Nat.le_trans hy (y.eval_le_line _))) ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  exact Nat.le_of_eq (by ac_rfl)

def join (x y : Width) : Width :=
  clamp (max x.cap y.cap) (max x.rate y.rate) (max x.offset y.offset)

theorem eval_join (x y : Width) (s : Nat) :
    max (x.eval s) (y.eval s) ≤ (x.join y).eval s := by
  have := Nat.mul_le_mul_right s (Nat.le_max_left x.rate y.rate)
  have := Nat.mul_le_mul_right s (Nat.le_max_right x.rate y.rate)
  rw [join,eval_clamp]
  unfold eval
  omega

@[simp] theorem zero_seq_zero (fixed : Nat) : zero.seq zero fixed = zero := rfl

@[simp] theorem zero_join_zero : zero.join zero = zero := rfl

@[simp] theorem eval_seq_zero (x : Width) (fixed s : Nat) :
    (x.seq zero fixed).eval s = x.eval s := by
  rw [seq,eval_clamp]
  simp [zero,eval]

@[simp] theorem eval_zero_seq (x : Width) (fixed s : Nat) :
    (zero.seq x fixed).eval s = x.eval (s + fixed) := by
  rw [seq,eval_clamp]
  simp [zero,eval,Nat.mul_add,Nat.add_assoc]

@[simp] theorem eval_join_zero (x : Width) (s : Nat) :
    (x.join zero).eval s = x.eval s := by
  rw [join,eval_clamp]
  simp [zero,eval]

@[simp] theorem eval_zero_join (x : Width) (s : Nat) :
    (zero.join x).eval s = x.eval s := by
  rw [join,eval_clamp]
  simp [zero,eval]

private def repeatFrom (x : Width) (fixed : Nat) : Nat → Width → Width
  | 0, y => y
  | k+1, y => repeatFrom x fixed k (x.seq y fixed)

private theorem repeat_succ (x : Width) (fixed k : Nat) (y : Width) :
    repeatFrom x fixed (k+1) y = x.seq (repeatFrom x fixed k y) fixed := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => exact ih (x.seq y fixed)

/-- A constant-only program skips iteration here. Accumulate the widths
of other loops in tail position, clamping after every composition. -/
def times (x : Width) (fixed visits : Nat) : Width :=
  if x.cap = 0 then zero else repeatFrom x fixed visits zero

@[simp] theorem times_zero (x : Width) (fixed : Nat) : x.times fixed 0 = zero := by
  simp [times,repeatFrom]

@[simp] theorem zero_times (fixed visits : Nat) : zero.times fixed visits = zero := rfl

theorem times_succ (x : Width) (fixed k : Nat) :
    x.times fixed (k+1) = x.seq (x.times fixed k) fixed := by
  unfold times
  split
  · rename_i h
    simp [seq,clamp,zero,h]
  · exact repeat_succ ..

theorem eval_times_zero (x : Width) (fixed s : Nat) :
    (x.times fixed 0).eval s = 0 := by simp

theorem eval_times_succ (x : Width) (fixed k s : Nat) :
    x.eval s + (x.times fixed k).eval (s + fixed + x.eval s) ≤
      (x.times fixed (k+1)).eval s := by
  rw [times_succ]
  exact eval_seq ..

@[simp] theorem cap_times (x : Width) (fixed visits : Nat) :
    (x.times fixed visits).cap = visits * x.cap := by
  induction visits with
  | zero => simp [zero]
  | succ k ih =>
    rw [times_succ,seq,clamp, Nat.succ_mul, Nat.add_comm (k * x.cap), ← ih]

/-- Repetition bounds both coefficient values by the sum of the caps. -/
theorem times_bounded (x : Width) (fixed visits : Nat) :
    let w := x.times fixed visits
    w.rate ≤ visits * x.cap ∧ w.offset ≤ visits * x.cap := by
  rw [← cap_times x fixed visits]
  cases visits with
  | zero => simp [zero]
  | succ k =>
    rw [times_succ]
    exact ⟨Nat.min_le_left ..,Nat.min_le_left ..⟩

/-- Compare the cap and the line separately so that refinement survives
substitution into any larger block. -/
def Le (x y : Width) : Prop :=
  x.cap ≤ y.cap ∧ x.rate ≤ y.rate ∧ x.offset ≤ y.offset

instance (x y : Width) : Decidable (x.Le y) := by unfold Le; infer_instance

variable {x y z w : Width}

theorem Le.refl (x : Width) : x.Le x := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Le.trans (h : x.Le y) (k : y.Le z) : x.Le z :=
  ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2.1 k.2.1,Nat.le_trans h.2.2 k.2.2⟩

theorem Le.eval (h : x.Le y) (s : Nat) : x.eval s ≤ y.eval s :=
  Nat.le_min.mpr ⟨Nat.le_trans (x.eval_le_cap s) h.1,
    Nat.le_trans (x.eval_le_line s) (Nat.add_le_add (Nat.mul_le_mul_right s h.2.1) h.2.2)⟩

private theorem clamp_le {c d a b i j : Nat} (cap : c ≤ d) (rate : a ≤ b) (offset : i ≤ j) :
    (clamp c a i).Le (clamp d b j) := by
  simp only [Le,clamp]
  omega

theorem Le.seq (h : x.Le y) (k : z.Le w) {a b : Nat} (le : a ≤ b) :
    (x.seq z a).Le (y.seq w b) :=
  clamp_le (Nat.add_le_add h.1 k.1)
    (Nat.add_le_add h.2.1 (Nat.mul_le_mul k.2.1 (Nat.add_le_add_left h.2.1 1)))
    (Nat.add_le_add (Nat.add_le_add h.2.2
      (Nat.mul_le_mul k.2.1 (Nat.add_le_add le h.2.2))) k.2.2)

theorem Le.join (h : x.Le y) (k : z.Le w) : (x.join z).Le (y.join w) := by
  unfold Le at h k
  unfold Width.join
  apply clamp_le <;> omega

theorem Le.times (h : x.Le y) {a b : Nat} (le : a ≤ b) (n : Nat) :
    (x.times a n).Le (y.times b n) := by
  induction n with
  | zero => rw [times_zero,times_zero]; exact .refl _
  | succ n ih => rw [times_succ,times_succ]; exact h.seq ih le

def fits (x y : Width) : Bool := decide (x.Le y)

theorem fits_sound (ok : x.fits y = true) (s : Nat) : x.eval s ≤ y.eval s :=
  Le.eval (of_decide_eq_true ok) s

@[simp] theorem fits_refl (x : Width) : x.fits x = true :=
  decide_eq_true (Le.refl x)

end Width
end Lorenz.Static
