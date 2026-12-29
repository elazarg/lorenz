import Lorenz.Wasm.Function

/-!
Inclusive unsigned ranges inferred from decoded instructions. The same
analysis checks dispatch over regions of budgets and returns value bounds
to callers of an optimized word function. Failure to prove a divisor
nonzero is inconclusive. A wrapping operation always has a safe fallback.
-/
namespace Lorenz.Wasm

structure Range where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

namespace Range

def any : Range := ⟨0,2^32-1⟩
def literal (v : Word) : Range := ⟨v.toNat,v.toNat⟩
def upper (n : Nat) : Range := ⟨0,min n (2^32-1)⟩
def join (x y : Range) : Range := ⟨min x.lo y.lo,max x.hi y.hi⟩
def Contains (r : Range) (w : Word) := r.lo ≤ w.toNat ∧ w.toNat ≤ r.hi
def single (r : Range) : Option Word := if r.lo = r.hi then some (BitVec.ofNat 32 r.lo) else none

theorem any_ok (w : Word) : any.Contains w := ⟨Nat.zero_le _,Nat.le_sub_one_of_lt w.isLt⟩

theorem lit_ok (w : Word) : (literal w).Contains w := ⟨Nat.le_refl _,Nat.le_refl _⟩

variable {x y c r : Range} {a b v w : Word}

theorem upper_ok {n : Nat} (h : w.toNat ≤ n) : (upper n).Contains w :=
  ⟨Nat.zero_le _,Nat.le_min.mpr ⟨h,Nat.le_sub_one_of_lt w.isLt⟩⟩

theorem single_ok (h : r.Contains v) (eq : r.single = some w) : v = w := by
  unfold single at eq
  split at eq
  · cases eq
    have e : r.lo = v.toNat := by unfold Contains at h; omega
    simp [e]
  · contradiction

theorem of_zero (h : r.Contains v) (z : r.hi = 0) : v = 0 := by
  apply BitVec.eq_of_toNat_eq
  have := h.2
  simpa [z] using this

theorem of_pos (h : r.Contains v) (p : 0 < r.lo) : v ≠ 0 := by
  intro hz
  subst v
  have := h.1
  simp at this
  omega

def test (yes no : Bool) : Range :=
  if yes then literal 1 else if no then literal 0 else ⟨0,1⟩

private theorem test_ok {yes no p : Bool} (one : yes → p) (zero : no → ¬p) :
    (test yes no).Contains (truth p) := by
  cases yes <;> cases no <;> cases p <;> first | (unfold Contains; decide) | contradiction | simp_all

def lt (x y : Range) := test (x.hi < y.lo) (y.hi ≤ x.lo)
def le (x y : Range) := test (x.hi ≤ y.lo) (y.hi < x.lo)

private theorem lt_ok (ha : x.Contains a) (hb : y.Contains b) :
    (x.lt y).Contains (truth (a < b)) := by
  apply test_ok <;> simp only [decide_eq_true_eq,BitVec.lt_def] <;>
    unfold Contains at * <;> omega

private theorem le_ok (ha : x.Contains a) (hb : y.Contains b) :
    (x.le y).Contains (truth (a ≤ b)) := by
  apply test_ok <;> simp only [decide_eq_true_eq,BitVec.le_def] <;>
    unfold Contains at * <;> omega

def eqz (x : Range) := test (x.hi == 0) (0 < x.lo)

theorem eqz_ok (ha : x.Contains a) : x.eqz.Contains (truth (a == 0)) := by
  apply test_ok
  · intro h
    exact beq_iff_eq.mpr (of_zero ha (beq_iff_eq.mp h))
  · intro h z
    exact of_pos ha (of_decide_eq_true h) (beq_iff_eq.mp z)

def choose (c x y : Range) :=
  if c.hi = 0 then y else if 0 < c.lo then x else x.join y

theorem choose_ok (hc : c.Contains v) (ha : x.Contains a) (hb : y.Contains b) :
    (choose c x y).Contains (if v = 0 then b else a) := by
  unfold choose
  split
  · rename_i h
    rw [ite_eq_left (of_zero hc h)]
    exact hb
  split
  · rename_i h
    rw [ite_eq_right (of_pos hc h)]
    exact ha
  simp only [Contains,join] at ha hb ⊢
  split <;> omega

private def apart (x y : Range) := x.hi < y.lo || y.hi < x.lo

private theorem apart_ok (ha : x.Contains a) (hb : y.Contains b)
    (disjoint : apart x y) : a ≠ b := by
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at disjoint
  intro e
  subst b
  unfold Contains at *
  omega

private def estimate (op : Bin) (x y : Range) : Option Range :=
  match op with
  | .eq => some (test false (apart x y))
  | .ne => some (test (apart x y) false)
  | .lt => some (x.lt y)
  | .gt => some (y.lt x)
  | .le => some (x.le y)
  | .ge => some (y.le x)
  | .add => some (upper (x.hi + y.hi))
  | .mul => some (upper (x.hi * y.hi))
  | .band => some (upper (min x.hi y.hi))
  | .bor => some ⟨max x.lo y.lo,min (x.hi + y.hi) (2^32-1)⟩
  | .div => if 0 < y.lo then some (upper (x.hi / y.lo)) else none
  | .rem => if 0 < y.lo then some (upper (min x.hi (y.hi-1))) else none
  | .shr => some (upper (if y.lo = y.hi then x.hi >>> (y.lo % 32) else x.hi))
  | _ => some any

private theorem estimate_ok {op : Bin} (ha : x.Contains a) (hb : y.Contains b)
    (ok : estimate op x y = some r) : ∃ w, op.apply a b = some w ∧ r.Contains w := by
  cases op <;> simp only [estimate,Bin.apply] at ok ⊢
  case div =>
    split at ok
    · rename_i h
      cases ok
      rw [ite_eq_right (of_pos hb h)]
      exact ⟨_,rfl,upper_ok (Nat.le_trans (Nat.div_le_div_right ha.2) (Nat.div_le_div_left hb.1 h))⟩
    · contradiction
  case rem =>
    split at ok
    · rename_i h
      cases ok
      rw [ite_eq_right (of_pos hb h)]
      have lt := Nat.mod_lt a.toNat (Nat.lt_of_lt_of_le h hb.1)
      exact ⟨_,rfl,upper_ok (Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le ..) ha.2,
        Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le lt hb.2)⟩)⟩
    · contradiction
  all_goals cases ok; refine ⟨_,rfl,?_⟩
  case eq =>
    apply test_ok
    · intro h; contradiction
    · intro h e
      exact apart_ok ha hb h (beq_iff_eq.mp e)
  case ne =>
    apply test_ok
    · intro h
      exact bne_iff_ne.mpr (apart_ok ha hb h)
    · intro h; contradiction
  case lt => exact lt_ok ha hb
  case le => exact le_ok ha hb
  case gt => exact lt_ok hb ha
  case ge => exact le_ok hb ha
  case add =>
    apply upper_ok
    rw [BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add ha.2 hb.2)
  case mul =>
    apply upper_ok
    rw [BitVec.toNat_mul]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul ha.2 hb.2)
  case band =>
    apply upper_ok
    exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left ha.2,Nat.le_trans Nat.and_le_right hb.2⟩
  case bor =>
    refine ⟨Nat.max_le.mpr ?_,Nat.le_min.mpr ⟨?_,(any_ok _).2⟩⟩
    · exact ⟨Nat.le_trans ha.1 Nat.left_le_or,Nat.le_trans hb.1 Nat.right_le_or⟩
    · exact Nat.le_trans Nat.or_le_add (Nat.add_le_add ha.2 hb.2)
  case shr =>
    apply upper_ok
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    split
    · have eq : b.toNat = y.lo := by unfold Contains at hb; omega
      rw [eq,Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right ha.2
    · exact Nat.le_trans (Nat.div_le_self ..) ha.2
  all_goals exact any_ok _

def binary (op : Bin) (x y : Range) : Option Range :=
  match x.single,y.single with
  | some a,some b => (op.apply a b).map literal
  | _,_ => estimate op x y

theorem binary_ok {op : Bin} (ha : x.Contains a) (hb : y.Contains b)
    (ok : binary op x y = some r) : ∃ w, op.apply a b = some w ∧ r.Contains w := by
  unfold binary at ok
  split at ok
  · rename_i _ _ _ _ ex ey
    rw [single_ok ha ex,single_ok hb ey]
    obtain ⟨w,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨w,eq,lit_ok _⟩
  · exact estimate_ok ha hb ok

end Range
end Lorenz.Wasm
