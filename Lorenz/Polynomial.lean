import Std

/-!
# Sparse polynomials with natural coefficients

Each key describes a monomial. Addition and comparison require decidable
key equality. Multiplication also requires a key operation that multiplies
the weights of its arguments.
-/
namespace Lorenz

abbrev Polynomial (K : Type) := List (K × Nat)

namespace Polynomial
variable {K : Type}

def eval (weight : K → Nat) : Polynomial K → Nat
  | [] => 0
  | (k, c) :: more => weight k * c + eval weight more

/-- Reordering the terms of a sum preserves the price for every
interpretation of the factors, including non-polynomial size terms. -/
theorem eval_perm (weight : K → Nat) {xs ys : Polynomial K} (h : xs.Perm ys) :
    eval weight xs = eval weight ys := by
  induction h with
  | nil => rfl
  | cons p _ ih => cases p; simp only [eval,ih]
  | swap p q _ => cases p; cases q; simp only [eval,Nat.add_left_comm]
  | trans _ _ ih jk => exact ih.trans jk

/-- Remove one matching coefficient. Soundness does not depend on a
uniqueness invariant for keys. -/
def take [DecidableEq K] (k : K) : Polynomial K → Nat × Polynomial K
  | [] => (0, [])
  | (j,c) :: xs =>
    if k = j then (c, xs) else
    let r := take k xs
    (r.1, (j,c) :: r.2)

theorem eval_take [DecidableEq K] (weight : K → Nat) (k : K) (xs : Polynomial K) :
    eval weight xs = weight k * (take k xs).1 + eval weight (take k xs).2 := by
  induction xs with
  | nil => simp [eval, take]
  | cons p xs ih =>
    obtain ⟨j,c⟩ := p
    by_cases h : k = j
    · simp [take, h, eval]
    · simp only [take, h, ite_false, eval]
      omega

def merge [DecidableEq K] (op : Nat → Nat → Nat) : Polynomial K → Polynomial K → Polynomial K
  | [], ys => ys
  | (k,c)::xs, ys =>
    let r := take k ys
    (k, op c r.1) :: merge op xs r.2

theorem eval_add [DecidableEq K] (weight : K → Nat) (xs ys : Polynomial K) :
    eval weight (merge (·+·) xs ys) = eval weight xs + eval weight ys := by
  induction xs generalizing ys with
  | nil => simp [eval, merge]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [merge, eval, ih, Nat.mul_add]
    have := eval_take weight k ys
    omega

theorem eval_max [DecidableEq K] (weight : K → Nat) (xs ys : Polynomial K) :
    max (eval weight xs) (eval weight ys) ≤ eval weight (merge max xs ys) := by
  induction xs generalizing ys with
  | nil => simp [eval, merge]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    have h := Nat.max_le.mp (ih (take k ys).2)
    simp only [merge, eval]
    apply Nat.max_le.mpr
    constructor
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left ..)) h.1
    · rw [eval_take weight k ys]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_right ..)) h.2

def scale (mul : K → K → K) (k : K) (c : Nat) (ys : Polynomial K) : Polynomial K :=
  ys.map fun (j,b) => (mul k j, c*b)

theorem eval_scale (weight : K → Nat) (mul : K → K → K)
    (h : ∀ i j, weight (mul i j) = weight i * weight j) (k : K) (c : Nat) (ys : Polynomial K) :
    eval weight (scale mul k c ys) = weight k * c * eval weight ys := by
  induction ys with
  | nil => simp [eval, scale]
  | cons p ys ih =>
    obtain ⟨j,b⟩ := p
    simp only [scale, List.map_cons, eval, Nat.mul_add] at *
    rw [ih]
    simp only [h, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def times [DecidableEq K] (mul : K → K → K) : Polynomial K → Polynomial K → Polynomial K
  | [], _ => []
  | (k,c)::xs, ys => merge (·+·) (scale mul k c ys) (times mul xs ys)

theorem eval_times [DecidableEq K] (weight : K → Nat) (mul : K → K → K)
    (h : ∀ i j, weight (mul i j) = weight i * weight j) (xs ys : Polynomial K) :
    eval weight (times mul xs ys) = eval weight xs * eval weight ys := by
  induction xs with
  | nil => simp [eval, times]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [times, eval_add, eval_scale weight mul h, eval, ih, Nat.add_mul]

def le [DecidableEq K] : Polynomial K → Polynomial K → Bool
  | [], _ => true
  | (k,c)::xs, ys =>
    let r := take k ys
    decide (c ≤ r.1) && le xs r.2

theorem le_sound [DecidableEq K] {xs ys : Polynomial K} (ok : le xs ys = true) (weight : K → Nat) :
    eval weight xs ≤ eval weight ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [le, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [eval_take weight k ys]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ok.1) (ih ok.2)

/-- Default number of coefficient operations budgeted for a comparison. -/
def workLimit : Nat := 131072

abbrev Expand (K : Type) := Nat → Option (Polynomial K × Nat)

/-- Charge for pairwise matching and the result lists before merging.
For multiplication each pair may be compared with every earlier pair.
Key-specific work, such as sorting a monomial, is up to the caller. -/
def combine (op : Polynomial K → Polynomial K → Polynomial K)
    (multiply : Bool) (x y : Expand K) : Expand K :=
  fun fuel => do
    let (a, f) ← x fuel
    let (b, g) ← y f
    let pairs := a.length * b.length
    let need := if multiply then pairs * (pairs+1) else a.length+b.length+pairs
    if need > g then none else some (op a b, g-need)

def Exact (proposal : Expand K) (p : Polynomial K) : Prop :=
  ∀ fuel r, proposal fuel = some r → r.1 = p

theorem combine_exact {x y : Expand K} {a b : Polynomial K}
    (op : Polynomial K → Polynomial K → Polynomial K)
    (m : Bool) (hx : Exact x a) (hy : Exact y b) :
    Exact (combine op m x y) (op a b) := by
  intro fuel r ok
  cases ex : x fuel with
  | none => simp [combine, ex] at ok
  | some first =>
    cases ey : y first.2 with
    | none => simp [combine, ex, ey] at ok
    | some second =>
      simp [combine, ex, ey] at ok
      rw [← ok.2, ← hx _ _ ex, ← hy _ _ ey]

/-- Expand and compare both sides under a single budget. -/
def boundedLe [DecidableEq K] (x y : Expand K) (fuel : Nat) : Bool :=
  match x fuel with
  | none => false
  | some (a,f) =>
    match y f with
    | none => false
    | some (b,g) => decide (a.length * b.length ≤ g) && le a b

theorem boundedLe_sound [DecidableEq K] {x y : Expand K} {a b : Polynomial K} {fuel : Nat}
    (hx : Exact x a) (hy : Exact y b) (ok : boundedLe x y fuel = true) :
    le a b = true := by
  unfold boundedLe at ok
  split at ok
  · contradiction
  · rename_i _ _ ex
    split at ok
    · contradiction
    · rename_i _ _ ey
      rw [← hx _ _ ex, ← hy _ _ ey]
      exact ((Bool.and_eq_true _ _).mp ok).2

end Polynomial
end Lorenz
