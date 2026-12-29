import Lorenz.Interval
import Lorenz.ScalarBound

/-!
# Word observations in owner contracts

Natural sizes may exceed the word range. Preserve a symbolic size on a
word read only if a proved ceiling rules out wraparound. For ranges
of words, a guard can succeed or fail for the whole interval. Compute
known operands with the language's own wrapping operators. Keep this
local analysis bounded and never run a user helper.
-/
namespace Lorenz.Static.Transfer
open Fact Scalar

variable {root : Tree} {m : Mark} {n : Nat} {x y : Word}

/-- A projection from a natural-valued measure to a word. -/
def asWord (m : Mark) : Mark :=
  match ceiling m with
  | some hi => if hi < 2^32 then m else .unknown
  | none => .unknown

theorem asWord_ok (h : Holds root m (.atom n)) :
    Holds root (asWord m) (.atom (BitVec.ofNat 32 n).toNat) := by
  unfold asWord
  split
  · rename_i hi yes
    split
    · rename_i lt
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ceiling_ok h yes) lt)]
      exact h
    · trivial
  · trivial

/-- The value under inspection is already a word, for example a saved
cell or a field projected by asWord. -/
def constant (m : Mark) : Option Word := do
  let k ← ceiling m
  if k ≤ (lower m).floor then some (BitVec.ofNat 32 k) else none

theorem constant_ok (h : Holds root m (.atom x.toNat)) (eq : constant m = some y) : x = y := by
  unfold constant at eq
  cases hi : ceiling m <;> simp only [hi,Option.bind_eq_bind,Option.bind] at eq
  · contradiction
  split at eq
  · rename_i k _
    have := Amount.floor_le root (lower m)
    have := lower_ok h
    have := ceiling_ok h hi
    have same : k = x.toNat := by omega
    simpa [same,eq_comm] using eq
  · contradiction

/-- Classify a guard if its whole interval lies on one side of zero. -/
def truth (m : Mark) : Option Bool :=
  if 0 < (lower m).floor then some true
  else if ceiling m = some 0 then some false
  else none

theorem truth_ok {b : Bool} (h : Holds root m (.atom x.toNat)) (eq : truth m = some b) :
    (x != 0) = b := by
  unfold truth at eq
  split at eq
  · rename_i pos
    cases eq
    have hne : x ≠ 0 := by
      intro he
      subst x
      exact Nat.not_lt_of_ge (Nat.le_trans (Amount.floor_le _ _) (lower_ok h)) pos
    exact bne_iff_ne.mpr hne
  split at eq <;> try contradiction
  rename_i hi
  cases eq
  have hx : x = 0 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (ceiling_ok h hi))
  simp [hx]

private def above (m : Mark) : Nat := (ceiling m).getD largest

private theorem above_ok (h : Holds root m (.atom x.toNat)) : x.toNat ≤ above m := by
  unfold above
  cases eq : ceiling m with
  | none => exact word_le _
  | some k => exact ceiling_ok h eq

private theorem floor_ok (h : Holds root m (.atom x.toNat)) : (lower m).floor ≤ x.toNat :=
  Nat.le_trans (Amount.floor_le _ _) (lower_ok h)

private def literal (w : Word) : Mark := .known (.lit w.toNat)

/-- A comparison of two intervals may hold throughout, fail
throughout, or depend on the value within them. -/
private def test (yes no : Prop) [Decidable yes] [Decidable no] : Mark :=
  if yes then literal 1 else if no then literal 0 else .atom (.lit 0) [.lit 1]

private theorem test_ok {yes no : Prop} [Decidable yes] [Decidable no] (b : Bool)
    (on : yes → b = true) (off : no → b = false) :
    Holds root (test yes no) (.atom (flag b).toNat) := by
  unfold test
  split
  · rw [on (by assumption)]
    exact known_ok rfl
  split
  · rw [off (by assumption)]
    exact known_ok rfl
  refine ⟨Nat.zero_le _, fun u mem => ?_⟩
  rw [List.mem_singleton.mp mem]
  change (flag b).toNat ≤ 1
  cases b <;> decide

private def window (lo hi : Nat) : Mark := .atom (.lit lo) [.lit hi]

private theorem window_ok {lo hi : Nat} (left : lo ≤ n) (right : n ≤ hi) :
    Holds root (window lo hi) (.atom n) := by
  refine ⟨left,fun t mem => ?_⟩
  rw [List.mem_singleton.mp mem]
  exact right

/-- Keep symbolic sums and differences where no wrap is possible.
If every result wraps, translate both endpoints by a full word.
Crossing a wrap point can leave just the general upper bound. -/
private def interval (op : Bin) (m n : Mark) : Mark :=
  let a := (lower m).floor
  let b := above m
  let c := (lower n).floor
  let d := above n
  let fallback := Mark.atom (.lit 0) [.lit (op.upper b d)]
  match op with
  | .add =>
    if b+d < 2^32 then add m n
    else if 2^32 ≤ a+c then window (a+c-2^32) (b+d-2^32) else fallback
  | .sub =>
    if d ≤ a then subtract m n
    else if b < c then window (2^32+a-d) (2^32+b-c) else fallback
  | .min => window (min a c) (min b d)
  | .max => window (max a c) (max b d)
  | .lt => test (b < c) (d ≤ a)
  | .gt => test (d < a) (b ≤ c)
  | .le => test (b ≤ c) (d < a)
  | .ge => test (d ≤ a) (b < c)
  | .eq => test (b ≤ c ∧ d ≤ a) (b < c ∨ d < a)
  | .ne => test (b < c ∨ d < a) (b ≤ c ∧ d ≤ a)
  | _ => fallback

private theorem interval_ok {v : Mark} (op : Bin)
    (h : Holds root m (.atom x.toNat)) (k : Holds root v (.atom y.toNat)) :
    Holds root (interval op m v) (.atom (op.eval x y).toNat) := by
  have a := floor_ok h
  have b := above_ok h
  have c := floor_ok k
  have d := above_ok k
  have fallback (f : Bin) : Holds root (.atom (.lit 0) [.lit (f.upper (above m) (above v))])
      (.atom (f.eval x y).toNat) := by
    refine ⟨Nat.zero_le _,fun t mem => ?_⟩
    rw [List.mem_singleton.mp mem]
    exact f.bound x y b d
  cases op
  case add =>
    simp only [interval]
    split
    · rw [Bin.eval, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact add_ok h k
    split
    · rw [Bin.eval, BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact window_ok (by omega) (by omega)
    · exact fallback _
  case sub =>
    simp only [interval]
    split
    · rw [Bin.eval, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      exact subtract_ok h k
    split
    · rw [Bin.eval, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      exact window_ok (by omega) (by omega)
    · exact fallback _
  case min | max =>
    simp only [interval, Bin.eval, BitVec.le_def]
    split <;> exact window_ok (by omega) (by omega)
  case eq | ne | lt | gt | le | ge =>
    simp only [interval, Bin.eval]
    apply test_ok <;> intro hp <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne,
        bne_iff_ne, bne_eq_false_iff_eq, ge_iff_le, gt_iff_lt, BitVec.le_def,
        BitVec.lt_def, ne_eq, ← BitVec.toNat_inj] <;> omega
  all_goals exact fallback _

private def binary (op : Bin) (m n : Mark) : Mark :=
  match constant m, constant n with
  | some a, some b => literal (op.eval a b)
  | _, _ => interval op m n

private theorem binary_ok {v : Mark} (op : Bin)
    (h : Holds root m (.atom x.toNat)) (k : Holds root v (.atom y.toNat)) :
    Holds root (binary op m v) (.atom (op.eval x y).toNat) := by
  unfold binary
  split
  · rename_i a b sa sb
    rw [constant_ok h sa, constant_ok k sb]
    exact known_ok rfl
  · exact interval_ok op h k

private def unary (op : Un) (m : Mark) : Mark :=
  match constant m with
  | some a => literal (op.eval a)
  | none => if op = .not then test (above m = 0) (0 < (lower m).floor) else .unknown

private theorem unary_ok (op : Un) (h : Holds root m (.atom x.toNat)) :
    Holds root (unary op m) (.atom (op.eval x).toNat) := by
  unfold unary
  split
  · rename_i a yes
    rw [constant_ok h yes]
    exact known_ok rfl
  split
  · subst op
    have lo := floor_ok h
    have hi := above_ok h
    have zero : (0 : Word).toNat = 0 := rfl
    simp only [Un.eval]
    apply test_ok <;> intro hp <;>
      simp only [beq_iff_eq, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, zero] <;> omega
  · trivial

/-- Pay once per visited expression node. Passing the remaining allowance
to the second operand gives skewed and balanced expressions the same limit.
Only the chosen value of a select is needed for this analysis. The
interpreter still evaluates and prices all three operands. -/
def foldWord (read : String → Mark) : Nat → Expr → Option (Mark × Nat)
  | 0, _ => none
  | n+1, .lit w => some (literal w,n)
  | n+1, .var key => some (read key,n)
  | n+1, .unary op a => do
    let (m,left) ← foldWord read n a
    return (unary op m,left)
  | n+1, .bin op a b => do
    let (x,left) ← foldWord read n a
    let (y,rest) ← foldWord read left b
    return (binary op x y,rest)
  | n+1, .select c a b => do
    let (x,left) ← foldWord read n c
    if ← truth x then foldWord read left a else foldWord read left b
  | _+1, .call .. => none

theorem foldWord_ok {read : String → Mark} {env : Env}
    (valid : ∀ key, Holds root (read key) (.atom (env key).toNat))
    {d : Nat} {e : Expr} {r : Mark × Nat} (eq : foldWord read d e = some r) :
    Holds root r.1 (.atom (e.eval env).toNat) ∧ r.2 < d := by
  cases d with
  | zero => simp [foldWord] at eq
  | succ d =>
    cases e <;> simp only [foldWord,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq,Option.pure_def] at eq
    case lit => subst r; exact ⟨known_ok rfl,Nat.lt_succ_self _⟩
    case var key => subst r; exact ⟨valid key,Nat.lt_succ_self _⟩
    case unary op a =>
      obtain ⟨⟨m,k⟩,h,rfl⟩ := eq
      have ih := foldWord_ok valid h
      exact ⟨unary_ok op ih.1,Nat.lt_succ_of_lt ih.2⟩
    case bin op a b =>
      obtain ⟨⟨u,i⟩,h,⟨v,j⟩,k,rfl⟩ := eq
      have left := foldWord_ok valid h
      have right := foldWord_ok valid k
      exact ⟨binary_ok op left.1 right.1,Nat.lt_succ_of_lt (Nat.lt_trans right.2 left.2)⟩
    case select c a b =>
      obtain ⟨⟨u,i⟩,h,v,yes,k⟩ := eq
      have cond := foldWord_ok valid h
      change Holds _ _ (.atom (if c.eval env != 0 then a.eval env else b.eval env).toNat) ∧ _
      rw [truth_ok cond.1 yes]
      split at k <;> simp_all only [ite_true]
      all_goals
        have chosen := foldWord_ok valid k
        exact ⟨chosen.1,Nat.lt_succ_of_lt (Nat.lt_trans chosen.2 cond.2)⟩
    case call => contradiction
termination_by structural e

/-- Prune only after elaborating and checking ownership of both arms. -/
def wordChoice : Flow := fun m =>
  match truth m.fst with
  | some yes => [if yes then .inl m.snd else .inr m.snd]
  | none => [.inl m.snd,.inr m.snd]

theorem wordChoice_ok (w : Word) (a : Tree) :
    Describes wordChoice (.pair (.atom w.toNat) a)
      (if w.toNat = 0 then .inr a else .inl a) := by
  intro root m h
  unfold wordChoice
  split
  · rename_i b eq
    rw [← truth_ok h.fst eq]
    have zero : w.toNat = 0 ↔ w = 0 := BitVec.toNat_inj (y := (0 : Word))
    by_cases hw : w = 0
    · rw [ite_eq_left (zero.mpr hw), ite_eq_right (by simp [hw])]
      exact ⟨_,List.mem_singleton_self _,h.snd⟩
    · rw [ite_eq_right (mt zero.mp hw), ite_eq_left (bne_iff_ne.mpr hw)]
      exact ⟨_,List.mem_singleton_self _,h.snd⟩
  · split
    · exact ⟨.inr m.snd,by simp,h.snd⟩
    · exact ⟨.inl m.snd,by simp,h.snd⟩

end Lorenz.Static.Transfer
