import Lorenz.Loan.Asymptotic
import Lorenz.Polynomial

/-!
# Checking symbolic loan prices

Expand nonnegative polynomials in two variables. Usually these are the
remaining length after a cut and the original bit length. For complete
records they can instead be the quotient and remainder of one division.
A join has a coefficientwise upper envelope. A successful
comparison covers both the omitted prefix and the infinite tail.
-/

namespace Lorenz.Loan
namespace Compare

/-- Charge complete records to the words they consume. Round only the
coefficient up, so the resulting per-word charge covers every length. -/
theorem mul_rows_le (c n d : Nat) : c * (n / d) ≤ ((c+d-1)/d) * n := by
  by_cases zero : d = 0
  · simp [zero]
  have enough : c ≤ ((c+d-1)/d) * d := by
    have := Nat.mod_add_div (c+d-1) d
    have := Nat.mod_lt (c+d-1) (Nat.pos_of_ne_zero zero)
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ ((c+d-1)/d) * d * (n/d) := Nat.mul_le_mul_right _ enough
    _ ≤ _ := by rw [Nat.mul_assoc, Nat.mul_comm d]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

abbrev Key := Nat × Nat
abbrev Poly := Polynomial Key

def weight (n d : Nat) (k : Key) := n ^ k.1 * d ^ k.2

private def product (i j : Key) : Key := (i.1 + j.1, i.2 + j.2)

private theorem weight_product (n d : Nat) (i j : Key) :
    weight n d (product i j) = weight n d i * weight n d j := by
  simp only [weight, product, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

-- Specialize the shared operations to the two exponents used by loans.
abbrev eval (n d : Nat) : Poly → Nat := Polynomial.eval (weight n d)
abbrev take (k : Key) : Poly → Nat × Poly := Polynomial.take k
abbrev merge (op : Nat → Nat → Nat) : Poly → Poly → Poly := Polynomial.merge op
abbrev scale (k : Key) (c : Nat) (ys : Poly) : Poly := Polynomial.scale product k c ys
abbrev times : Poly → Poly → Poly := Polynomial.times product
abbrev le : Poly → Poly → Bool := Polynomial.le

theorem eval_take (n d : Nat) (k : Key) (xs : Poly) :
    eval n d xs = weight n d k * (take k xs).1 + eval n d (take k xs).2 :=
  Polynomial.eval_take (weight n d) k xs

theorem eval_add (n d : Nat) (xs ys : Poly) :
    eval n d (merge (·+·) xs ys) = eval n d xs + eval n d ys :=
  Polynomial.eval_add (weight n d) xs ys

theorem eval_max (n d : Nat) (xs ys : Poly) :
    max (eval n d xs) (eval n d ys) ≤ eval n d (merge max xs ys) :=
  Polynomial.eval_max (weight n d) xs ys

theorem eval_scale (n d : Nat) (k : Key) (c : Nat) (ys : Poly) :
    eval n d (scale k c ys) = weight n d k * c * eval n d ys :=
  Polynomial.eval_scale (weight n d) product (weight_product n d) k c ys

theorem eval_times (n d : Nat) (xs ys : Poly) :
    eval n d (times xs ys) = eval n d xs * eval n d ys :=
  Polynomial.eval_times (weight n d) product (weight_product n d) xs ys

theorem le_sound {xs ys : Poly} (ok : le xs ys = true) (n d : Nat) :
    eval n d xs ≤ eval n d ys :=
  Polynomial.le_sound ok (weight n d)

/-- A lower estimate only needs one arm of a join. Across the tail,
capped lengths and record counts are at least their value at the cut.
The full length always bounds the count of complete records. -/
def poly (cut : Nat) (upper : Bool) : Bound → Poly
  | .lit c => [((0,0),c)]
  | .size | .rows 1 => [((1,0),1), ((0,0),cut)]
  | .depth => [((0,1),1)]
  | .capped k => [((0,0),if upper then k else min cut k)]
  | .rows 0 => [((0,0),0)]
  | .rows (d+2) => if upper then [((1,0),1), ((0,0),cut)] else [((0,0),cut/(d+2))]
  | .add a b => merge (·+·) (poly cut upper a) (poly cut upper b)
  | .mul a b => times (poly cut upper a) (poly cut upper b)
  | .join a b =>
    if upper then merge max (poly cut true a) (poly cut true b) else poly cut false a

private def subst (x y : Bound) (row : Nat → Bound) : Bound → Bound
  | .lit c => .lit c
  | .size => x
  | .depth => y
  | .capped k => .capped k
  | .rows d => row d
  | .add a b => .add (subst x y row a) (subst x y row b)
  | .mul a b => .mul (subst x y row a) (subst x y row b)
  | .join a b => .join (subst x y row a) (subst x y row b)

private def Encloses (n d cut : Nat) (p : Bound) (v : Nat) : Prop :=
  eval n d (poly cut false p) ≤ v ∧ v ≤ eval n d (poly cut true p)

/-- Use the same polynomial certificate for any proved change of
variables, including a shift or a joint constraint on length and depth.
Capped terms need only the lower bound on the original length. -/
private theorem encloses_subst (p : Bound) {n d cut m : Nat} {x y : Bound} {row : Nat → Bound}
    (tail : cut ≤ m) (hx : Encloses n d cut x m) (hy : Encloses n d cut y (bits m))
    (hr : ∀ k, Encloses n d cut (row k) (m/k)) :
    Encloses n d cut (subst x y row p) (p.eval m) := by
  unfold Encloses at *
  induction p with
  | size => exact hx
  | depth => exact hy
  | rows k => exact hr k
  | capped k =>
    simp [subst, poly, Bound.eval, eval, Polynomial.eval, weight]
    omega
  | lit => simp [subst, poly, Bound.eval, eval, Polynomial.eval, weight]
  | add a b h k =>
    simp only [subst, poly, Bound.eval, eval_add]
    exact ⟨Nat.add_le_add h.1 k.1, Nat.add_le_add h.2 k.2⟩
  | mul a b h k =>
    simp only [subst, poly, Bound.eval, eval_times]
    exact ⟨Nat.mul_le_mul h.1 k.1, Nat.mul_le_mul h.2 k.2⟩
  | join a b h k =>
    simp only [subst, poly, Bound.eval, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨Nat.le_trans h.1 (Nat.le_max_left ..), Nat.le_trans ?_ (eval_max ..)⟩
    exact Nat.max_le.mpr ⟨Nat.le_trans h.2 (Nat.le_max_left ..), Nat.le_trans k.2 (Nat.le_max_right ..)⟩

theorem bounds (p : Bound) (n cut : Nat) :
    eval n (bits (n+cut)) (poly cut false p) ≤ p.eval (n+cut) ∧
    p.eval (n+cut) ≤ eval n (bits (n+cut)) (poly cut true p) := by
  have same : subst .size .depth .rows p = p := by induction p <;> simp_all [subst]
  have hx : Encloses n (bits (n+cut)) cut .size (n+cut) := by
    simp [Encloses, poly, eval, Polynomial.eval, weight]
  have hy : Encloses n (bits (n+cut)) cut .depth (bits (n+cut)) := by
    simp [Encloses, poly, eval, Polynomial.eval, weight]
  have hr (k : Nat) : Encloses n (bits (n+cut)) cut (.rows k) ((n+cut)/k) := by
    match k with
    | 0 | 1 => simp [Encloses, poly, eval, Polynomial.eval, weight]
    | k+2 =>
      simp [Encloses, poly, eval, Polynomial.eval, weight]
      exact ⟨Nat.div_le_div_right (Nat.le_add_left ..),Nat.div_le_self ..⟩
  simpa only [same, Encloses] using encloses_subst p (Nat.le_add_left _ _) hx hy hr

-- The specification above is unbounded. The checker charges both
-- expansions and their final comparison to the same budget.
abbrev workLimit := Polynomial.workLimit

private def expand (cut : Nat) (upper : Bool) : Bound → Polynomial.Expand Key
  | .lit c => fun f => some ([((0,0),c)], f)
  | .size => fun f => some ([((1,0),1), ((0,0),cut)], f)
  | .depth => fun f => some ([((0,1),1)], f)
  | .capped k => fun f => some (poly cut upper (.capped k), f)
  | .rows d => fun f => some (poly cut upper (.rows d), f)
  | .add a b => Polynomial.combine (merge (·+·)) false (expand cut upper a) (expand cut upper b)
  | .mul a b => Polynomial.combine times true (expand cut upper a) (expand cut upper b)
  | .join a b =>
    if upper then Polynomial.combine (merge max) false (expand cut true a) (expand cut true b)
    else expand cut false a

private theorem expand_exact (cut : Nat) (b : Bound) (upper : Bool) :
    Polynomial.Exact (expand cut upper b) (poly cut upper b) := by
  induction b generalizing upper with
  | lit | size | depth | capped | rows => intro f r ok; cases ok; rfl
  | add _ _ l r | mul _ _ l r => exact Polynomial.combine_exact _ _ (l _) (r _)
  | join _ _ l r =>
    cases upper
    · exact l false
    · exact Polynomial.combine_exact _ _ (l true) (r true)

/-- All source ceilings (including procedure budgets) pass through this
check, even if comparing the formula with itself needs no expansion. -/
def affordable (b : Bound) : Bool := (expand 0 true b workLimit).isSome

private def boundedLe (a b : Bound) (cut : Nat) : Bool :=
  Polynomial.boundedLe (expand cut true a) (expand cut false b) workLimit

private theorem boundedLe_sound {a b : Bound} {cut : Nat} (ok : boundedLe a b cut = true) :
    le (poly cut true a) (poly cut false b) = true :=
  Polynomial.boundedLe_sound (expand_exact cut a true) (expand_exact cut b false) ok

/-- The derived ordering is opaque in the kernel. Use the same constructor
and field order by structural recursion so closed comparisons can reduce. -/
private def order : Bound → Bound → Ordering
  | .lit m, .lit n | .capped m, .capped n | .rows m, .rows n => compare m n
  | .add a b, .add c d | .mul a b, .mul c d | .join a b, .join c d =>
    match order a c with
    | .eq => order b d
    | other => other
  | a, b => compare a.ctorIdx b.ctorIdx

/-- Canonicalize maxima before choosing a lower arm for the fallback
comparison. Keep the result independent of the order of source branches. -/
private def ordered : Bound → Bound
  | .join a b =>
    let x := ordered a
    let y := ordered b
    if order x y == .lt then .join y x else .join x y
  | .mul a b => .mul (ordered a) (ordered b)
  | .add a b => .add (ordered a) (ordered b)
  | x => x

private theorem ordered_eval (x : Bound) (n : Nat) : (ordered x).eval n = x.eval n := by
  induction x with
  | join a b ha hb =>
    simp only [ordered]
    split <;> simp [Bound.eval, ha, hb, Nat.max_comm]
  | _ => simp_all [ordered, Bound.eval]

def verify (a b : Bound) (cut : Nat) : Bool :=
  decide (cut ≤ 8) &&
    (List.range cut).all (fun n => decide (a.eval n ≤ b.eval n)) &&
    boundedLe a (ordered b) cut

theorem verify_sound {a b : Bound} {cut : Nat} (ok : verify a b cut = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨⟨_, small⟩, large⟩ := ok
  by_cases h : n < cut
  · exact of_decide_eq_true (List.all_eq_true.mp small n (List.mem_range.mpr h))
  · have tail := Nat.le_trans (bounds a (n-cut) cut).2
      (Nat.le_trans (le_sound (boundedLe_sound large) _ _) (bounds (ordered b) (n-cut) cut).1)
    simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt h), ordered_eval] using tail

/-- Beyond 2^k, write d = floor(log₂ n) - k. Since 2^d ≥ d+1,
n = 2^k + 2^k*d + r with r ≥ 0. Thus we can compare polynomials in
r and d, without treating n and bits(n) as independent quantities. -/
private def coupled (k : Nat) : Bound → Bound :=
  let x := Bound.add .size (.mul (.lit (2^k)) .depth)
  subst x (.add .depth (.lit (k+1))) (fun _ => .join (.lit 0) x)

private theorem envelope {n d cut m v : Nat} {x : Bound} (hx : Encloses n d cut x m)
    (le : v ≤ m) : Encloses n d cut (.join (.lit 0) x) v := by
  constructor
  · simp [poly, eval, Polynomial.eval, weight]
  · exact Nat.le_trans le
      (Nat.le_trans hx.2 (Nat.le_trans (Nat.le_max_right ..) (eval_max ..)))

private theorem coordinates {k n : Nat} (h : 2^k ≤ n) :
    ∃ r d, ∀ p, Encloses r d (2^k) (coupled k p) (p.eval n) := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have nz : n ≠ 0 := by omega
  have hk := (Nat.le_log2 nz).2 h
  let d := n.log2 - k
  have sum : d + k = n.log2 := by unfold d; omega
  have enough : 2^k + 2^k * d ≤ n := by
    calc
      _ = 2^k * (d+1) := by rw [Nat.mul_succ,Nat.add_comm]
      _ ≤ 2^k * 2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2^n.log2 := by rw [← Nat.pow_add, Nat.add_comm, sum]
      _ ≤ n := Nat.log2_self_le nz
  let r := n - (2^k + 2^k * d)
  have hx : Encloses r d (2^k) (.add .size (.mul (.lit (2^k)) .depth)) n := by
    simp only [Encloses, poly, eval_add, eval_times, eval, Polynomial.eval, weight,
      Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero]
    unfold r
    omega
  refine ⟨r,d,fun p => encloses_subst p h hx ?_ (fun _ => envelope hx (Nat.div_le_self ..))⟩
  · simp [Encloses, poly, eval_add, eval, Polynomial.eval, weight, bits, nz]
    <;> omega

def verifyCoupled (a b : Bound) (k : Nat) : Bool :=
  decide (k ≤ 3) &&
    (List.range (2^k)).all (fun n => decide (a.eval n ≤ b.eval n)) &&
    boundedLe (coupled k a) (coupled k (ordered b)) (2^k)

theorem verifyCoupled_sound {a b : Bound} {k : Nat}
    (ok : verifyCoupled a b k = true) (n : Nat) : a.eval n ≤ b.eval n := by
  simp only [verifyCoupled, Bool.and_eq_true] at ok
  obtain ⟨⟨_,small⟩,large⟩ := ok
  by_cases h : n < 2^k
  · exact of_decide_eq_true (List.all_eq_true.mp small n (List.mem_range.mpr h))
  obtain ⟨r,d,valid⟩ := coordinates (Nat.le_of_not_gt h)
  rw [← ordered_eval b]
  exact Nat.le_trans (valid a).2
    (Nat.le_trans (le_sound (boundedLe_sound large) r d) (valid (ordered b)).1)

/-- Use the two polynomial variables for the quotient and remainder.
Then both `rows(n,k)` and `n = k*q + r` are exact. Other row sizes
and bit lengths remain between zero and the original length. -/
private def records (k : Nat) (q : Bound) : Bound → Bound :=
  let x := Bound.add (.mul (.lit k) q) .depth
  let other := Bound.join (.lit 0) x
  subst x other (fun j => if j = k then q else other)

private theorem records_ok {k n u : Nat} {q : Bound} (hq : Encloses u (n%k) 0 q (n/k))
    (p : Bound) : Encloses u (n%k) 0 (records k q p) (p.eval n) := by
  have hx : Encloses u (n%k) 0 (.add (.mul (.lit k) q) .depth) n := by
    have lo := Nat.add_le_add_right (Nat.mul_le_mul_left k hq.1) (n%k)
    have hi := Nat.add_le_add_right (Nat.mul_le_mul_left k hq.2) (n%k)
    rw [Nat.div_add_mod] at lo hi
    simpa [Encloses,poly,eval_add,eval_times,eval,Polynomial.eval,weight] using And.intro lo hi
  have small : bits n ≤ n := by
    by_cases z : n = 0
    · simp [bits,z]
    rw [bits, ite_eq_right z]
    exact Nat.lt_of_not_ge fun h => Nat.not_le_of_gt Nat.lt_two_pow_self ((Nat.le_log2 z).mp h)
  refine encloses_subst p (Nat.zero_le _) hx (envelope hx small) ?_
  intro j
  split
  · subst j
    exact hq
  · exact envelope hx (Nat.div_le_self ..)

private def firstRow : Bound → Option Nat
  | .rows k => some k
  | .add a b | .mul a b | .join a b => firstRow a <|> firstRow b
  | _ => none

/-- A quadratic term can cover a smaller linear term once there is a
complete record. If the direct check fails, compare at q = 0 and then
substitute q = u + 1. The remainder stays symbolic in both checks, so
the number of comparisons is independent of the record size. -/
private def verifyRows (a b : Bound) : Bool :=
  match firstRow a <|> firstRow b with
  | none => false
  | some k =>
    let target := ordered b
    let test := fun q => boundedLe (records k q a) (records k q target) 0
    test .size || (test (.lit 0) && test (.add .size (.lit 1)))

private theorem verifyRows_sound {a b : Bound} (ok : verifyRows a b = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  unfold verifyRows at ok
  split at ok
  · contradiction
  rename_i k _
  rw [← ordered_eval b]
  have valid (q : Bound) (u : Nat) (hq : Encloses u (n%k) 0 q (n/k))
      (h : boundedLe (records k q a) (records k q (ordered b)) 0 = true) :
      a.eval n ≤ (ordered b).eval n :=
    Nat.le_trans (records_ok hq a).2 (Nat.le_trans
      (le_sound (boundedLe_sound h) _ _) (records_ok hq (ordered b)).1)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with direct | ⟨first,rest⟩
  · exact valid .size (n/k) (by simp [Encloses,poly,eval,Polynomial.eval,weight]) direct
  cases eq : n/k with
  | zero => exact valid (.lit 0) 0 (by simp [eq,Encloses,poly,eval,Polynomial.eval,weight]) first
  | succ u =>
    exact valid (.add .size (.lit 1)) u
      (by simp [eq,Encloses,poly,eval_add,eval,Polynomial.eval,weight]) rest

private def usesDepth : Bound → Bool
  | .depth => true
  | .mul a b | .add a b | .join a b => usesDepth a || usesDepth b
  | _ => false

/-- Compare corresponding arms in either order before expanding a maximum. -/
def aligned : Bound → Bound → Bool
  | .lit a, .lit b => decide (a ≤ b)
  | .size, .size | .depth, .depth | .capped _, .size => true
  | .rows _, .size => true
  | .rows d, .rows e => decide (d = 0 ∨ 0 < e ∧ e ≤ d)
  | .capped k, .capped j | .capped k, .lit j => decide (k ≤ j)
  | .add a b, .add c d | .mul a b, .mul c d => aligned a c && aligned b d
  | .join a b, .join c d =>
    (aligned a c && aligned b d) || (aligned a d && aligned b c)
  | _, _ => false

@[simp] theorem aligned_refl (x : Bound) : aligned x x = true := by
  induction x <;> simp_all [aligned]
  omega

theorem aligned_sound {x y : Bound} (h : aligned x y = true) (n : Nat) :
    x.eval n ≤ y.eval n := by
  induction x generalizing y <;> cases y <;>
    simp only [aligned, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    <;> try contradiction
  case lit.lit => exact h
  case size.size | depth.depth => exact Nat.le_refl _
  case rows.size => exact Nat.div_le_self ..
  case rows.rows =>
    rcases h with rfl | ⟨pos,le⟩
    · simp [Bound.eval]
    · exact Nat.div_le_div_left le pos
  case capped.size | capped.capped | capped.lit => simp only [Bound.eval]; omega
  case add.add a b p q c d => exact Nat.add_le_add (p h.1) (q h.2)
  case mul.mul a b p q c d => exact Nat.mul_le_mul (p h.1) (q h.2)
  case join.join a b p q c d =>
    rcases h with h | h
    · exact Nat.max_le.mpr ⟨Nat.le_trans (p h.1) (Nat.le_max_left ..),
        Nat.le_trans (q h.2) (Nat.le_max_right ..)⟩
    · exact Nat.max_le.mpr ⟨Nat.le_trans (p h.1) (Nat.le_max_right ..),
        Nat.le_trans (q h.2) (Nat.le_max_left ..)⟩

/-- Mixed record sizes can each contribute a per-word coefficient. -/
private def perWord : Bound → Bound → Bound
  | .lit c, .rows d | .rows d, .lit c => .mul (.lit ((c+d-1)/d)) .size
  | a, b => .mul a b

private theorem perWord_le (a b : Bound) (n : Nat) :
    a.eval n * b.eval n ≤ (perWord a b).eval n := by
  unfold perWord
  split
  · exact mul_rows_le ..
  · rw [Nat.mul_comm]
    exact mul_rows_le ..
  · exact Nat.le_refl _

/-- A cap can also be charged to the full length. -/
private def byLength : Bound → Bound
  | .capped _ => .size
  | .add a b => .add (byLength a) (byLength b)
  | .mul a b => perWord (byLength a) (byLength b)
  | .join a b => .join (byLength a) (byLength b)
  | a => a

private theorem le_byLength (a : Bound) (n : Nat) :
    a.eval n ≤ (byLength a).eval n := by
  induction a with
  | lit | size | depth | rows => exact Nat.le_refl _
  | capped => exact Nat.min_le_left ..
  | add _ _ h k => exact Nat.add_le_add h k
  | mul _ _ h k => exact Nat.le_trans (Nat.mul_le_mul h k) (perWord_le ..)
  | join _ _ h k =>
    exact Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left ..),
      Nat.le_trans k (Nat.le_max_right ..)⟩

private def usesProjection : Bound → Bool
  | .capped _ | .rows _ => true
  | .mul a b | .add a b | .join a b => usesProjection a || usesProjection b
  | _ => false

end Compare

def Bound.fits (a b : Bound) : Bool :=
  Compare.aligned a b ||
    (!decide (b.growth < a.growth) &&
      ([0,1,2,4,8].any (Compare.verify a b) ||
        ((Compare.usesDepth a || Compare.usesDepth b) &&
          [0,1,2,3].any (Compare.verifyCoupled a b)) ||
        (Compare.usesProjection a && Compare.verify (Compare.byLength a) b 0) ||
        Compare.verifyRows a b))

theorem Bound.fits_sound {a b : Bound} (h : a.fits b = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with same | ⟨_,((checked | ⟨_,coupled⟩) | ⟨_,expanded⟩) | rows⟩
  · exact Compare.aligned_sound same n
  · obtain ⟨_, _, ok⟩ := List.any_eq_true.mp checked
    exact Compare.verify_sound ok n
  · obtain ⟨_, _, ok⟩ := List.any_eq_true.mp coupled
    exact Compare.verifyCoupled_sound ok n
  · exact Nat.le_trans (Compare.le_byLength a n) (Compare.verify_sound expanded n)
  · exact Compare.verifyRows_sound rows n

/-- Early rejection by growth loses no possible all-length comparison. -/
theorem Bound.growth_refutes {a b : Bound} (h : b.growth < a.growth) :
    ¬ ∀ n, a.eval n ≤ b.eval n := by
  obtain ⟨N,larger⟩ := Bound.growth_lt h 1
  intro covers
  have := larger N (Nat.le_refl _)
  rw [Nat.one_mul] at this
  exact Nat.not_le_of_gt this (covers N)

/-- A published bound carries evidence of coverage at every length. -/
structure Quote (actual : Bound) where
  bill : Bound
  valid : ∀ n, actual.eval n ≤ bill.eval n
  deriving Repr

def Quote.exact (a : Bound) : Quote a := ⟨a, fun _ => Nat.le_refl _⟩

def Quote.publish {a : Bound} (q : Quote a) (b : Bound) (h : q.bill.fits b = true) : Quote a :=
  ⟨b, fun n => Nat.le_trans (q.valid n) (Bound.fits_sound h n)⟩

end Lorenz.Loan
