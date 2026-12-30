import Lorenz.Loan.Compare

/-!
# One switch between price formulas

A successful comparison lets a caller choose the larger arm using only
the input length. We solve affine crossings by division. For other shapes
we can certify dominance or verify a small prefix and a shifted tail.
-/
namespace Lorenz.Loan.Bound

/-- Slope and intercept. A constant scales a line and zero annihilates
any formula. A join stays affine when one line dominates the other. -/
def line : Bound → Option (Nat × Nat)
  | .lit k => some (0,k)
  | .size => some (1,0)
  | .depth | .capped _ | .rows _ => none
  | .add a b => do
    let x ← line a
    let y ← line b
    return (x.1 + y.1, x.2 + y.2)
  | .mul a b =>
    match line a, line b with
    | some (0,0), _ | _, some (0,0) => some (0,0)
    | some (0,c), some y | some y, some (0,c) => some (c * y.1, c * y.2)
    | _, _ => none
  | .join a b => do
    let x ← line a
    let y ← line b
    if x.1 ≤ y.1 ∧ x.2 ≤ y.2 then some y
    else if y.1 ≤ x.1 ∧ y.2 ≤ x.2 then some x
    else none

theorem line_sound {b : Bound} {r : Nat × Nat} (h : line b = some r) (n : Nat) :
    b.eval n = n * r.1 + r.2 := by
  induction b generalizing r
  case lit | size => cases h; simp [eval]
  case depth | capped | rows => contradiction
  case mul a b ha hb =>
    rw [line] at h
    rw [eval]
    split at h <;> cases h
    · rename_i hx
      simp [ha hx]
    · rename_i hy _
      simp [hb hy]
    all_goals
      rename_i hx hy
      simp [ha hx, hb hy, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  all_goals
    rename_i a b ha hb
    simp only [line, bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x,hx,y,hy,h⟩ := h
    rw [eval, ha hx, hb hy]
  case add =>
    cases h
    simp [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  case join =>
    split at h
    · rename_i le
      cases h
      exact Nat.max_eq_right (Nat.add_le_add (Nat.mul_le_mul_left _ le.1) le.2)
    split at h
    · rename_i le
      cases h
      exact Nat.max_eq_left (Nat.add_le_add (Nat.mul_le_mul_left _ le.1) le.2)
    contradiction

/-- The later line must keep up in slope. Round the positive intercept
gap divided by the slope difference up, including exact ties in the tail. -/
private def intersect (x y : Nat × Nat) : Option Nat :=
  if x.1 ≤ y.1 ∧ x.2 ≤ y.2 then some 0
  else if x.1 < y.1 then some ((x.2 - y.2 - 1) / (y.1 - x.1) + 1)
  else none

private theorem intersect_sound {x y : Nat × Nat} {k : Nat}
    (h : intersect x y = some k) (n : Nat) :
    let a := n * x.1 + x.2
    let b := n * y.1 + y.2
    max a b = if n < k then a else b := by
  unfold intersect at h
  split at h
  · rename_i le
    cases h
    exact Nat.max_eq_right (Nat.add_le_add (Nat.mul_le_mul_left _ le.1) le.2)
  rename_i large
  split at h
  · rename_i slope
    cases h
    have pos : 0 < y.1 - x.1 := by omega
    simp only [Nat.lt_succ_iff, Nat.le_div_iff_mul_le pos, Nat.mul_sub]
    split <;> omega
  contradiction

/-- Substitute n + k without expanding any products. Leave depth and
record counts to the comparison of the actual prices. -/
private def shift (k : Nat) : Bound → Option Bound
  | .lit c => some (.lit c)
  | .size => some (.add .size (.lit k))
  | .depth | .rows _ => none
  | .capped c => some (if c ≤ k then .lit c else .add (.lit k) (.capped (c-k)))
  | .add a b => do return .add (← shift k a) (← shift k b)
  | .mul a b => do return .mul (← shift k a) (← shift k b)
  | .join a b => do return .join (← shift k a) (← shift k b)

private theorem shift_eval {k : Nat} {a x : Bound} (h : shift k a = some x) (n : Nat) :
    x.eval n = a.eval (n + k) := by
  induction a generalizing x with
  | lit | size => cases h; rfl
  | depth | rows => contradiction
  | capped c => cases h; split <;> simp only [eval] <;> omega
  | add a b ha hb | mul a b ha hb | join a b ha hb =>
    simp only [shift, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    simp only [eval, ha hu, hb hv]

private def check (a b : Bound) (k : Nat) : Bool :=
  decide (a.eval k ≤ b.eval k) &&
    (List.range k).all (fun n => decide (b.eval n ≤ a.eval n)) &&
    match shift k a, shift k b with
    | some x, some y => Compare.verify x y 0
    | _, _ => false

private theorem check_sound {a b : Bound} {k : Nat} (h : check a b k = true) (n : Nat) :
    max (a.eval n) (b.eval n) = if n < k then a.eval n else b.eval n := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨_,small⟩,large⟩ := h
  split
  · rename_i before
    exact Nat.max_eq_left (of_decide_eq_true
      (List.all_eq_true.mp small n (List.mem_range.mpr before)))
  rename_i after
  split at large
  · rename_i x y hx hy
    have le := Compare.verify_sound large (n-k)
    rw [shift_eval hx, shift_eval hy, Nat.sub_add_cancel (Nat.le_of_not_gt after)] at le
    exact Nat.max_eq_right le
  contradiction

/-- Find one cut, with the earlier arm on the left and the later one
on the right. Reverse the arguments to try the other orientation.
Affine cuts are unbounded. Beyond the ordinary dominance test we inspect
eight lengths and try one tail with the existing comparison work limit. -/
def crossing (early late : Bound) : Option Nat :=
  match line early, line late with
  | some x, some y => intersect x y
  | _, _ =>
    if early.fits late then some 0 else
    -- Try the length after the last strict win. Ties need no special treatment.
    let k := (List.range 8).foldl (fun k n => if late.eval n < early.eval n then n+1 else k) 0
    if k > 0 && check early late k then some k else none

theorem crossing_sound {early late : Bound} {cut : Nat} (h : early.crossing late = some cut)
    (n : Nat) :
    max (early.eval n) (late.eval n) = if n < cut then early.eval n else late.eval n := by
  unfold crossing at h
  split at h
  · rename_i x y hx hy
    rw [line_sound hx, line_sound hy]
    exact intersect_sound h n
  split at h
  · rename_i fits
    cases h
    exact Nat.max_eq_right (fits_sound fits n)
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    exact check_sound (Bool.and_eq_true_iff.mp ok).2 n
  contradiction

end Lorenz.Loan.Bound
