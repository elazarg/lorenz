import Lorenz.Polynomial
import Lorenz.Loan.Compare

/-!
# Prices indexed by stream readers

A key is a sorted list of reader positions. Each occurrence contributes
one factor of the corresponding length. Multiplication merges two sorted
lists, so a nested scan has the same key in either order. Soundness only
uses the permutation property and holds even for arbitrary lists of terms.
-/
namespace Lorenz.Stream

abbrev Rates := Polynomial (List Nat)

namespace Rates

def weight (len : Nat → Nat) (is : List Nat) : Nat := (is.map len).prod

def eval (len : Nat → Nat) (p : Rates) := Polynomial.eval (weight len) p

def atLengths (ns : List Nat) (p : Rates) := eval (fun i => ns[i]?.getD 0) p

def «scoped» (arity : Nat) (p : Rates) : Bool :=
  p.all fun t => t.1.all fun i => decide (i < arity)

def lit (k : Nat) : Rates := if k = 0 then [] else [([], k)]
def reader (i : Nat) : Rates := [([i], 1)]
def plus (x y : Rates) := Polynomial.merge (·+·) x y
def join (x y : Rates) := Polynomial.merge max x y

/- The kernel can evaluate the structural fold on literal keys. Compiled
checkers use the standard library's tail-recursive merge directly. -/
private def mergeHead (x : Nat) (next : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: next []
  | y::ys => if x ≤ y then x :: next (y::ys) else y :: mergeHead x next ys

private def keyProduct (xs ys : List Nat) := xs.foldr mergeHead id ys

private def merged (xs ys : List Nat) := xs.merge ys

@[csimp] private theorem keyProduct_merge : keyProduct = merged := by
  funext xs ys
  unfold keyProduct merged
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeHead, ih]
    | cons y ys hy =>
      rw [List.merge.eq_3]
      simp only [List.foldr_cons, mergeHead, decide_eq_true_eq, ih] at *
      rw [hy]

def times (x y : Rates) := Polynomial.times keyProduct x y

theorem eval_lit (len : Nat → Nat) (k : Nat) : eval len (lit k) = k := by
  unfold lit
  split <;> simp_all [eval, Polynomial.eval, weight]

theorem eval_reader (len : Nat → Nat) (i : Nat) : eval len (reader i) = len i := by
  simp [reader, eval, Polynomial.eval, weight]

theorem eval_plus (len : Nat → Nat) (x y : Rates) :
    eval len (plus x y) = eval len x + eval len y :=
  Polynomial.eval_add _ x y

theorem eval_join (len : Nat → Nat) (x y : Rates) :
    max (eval len x) (eval len y) ≤ eval len (join x y) :=
  Polynomial.eval_max _ x y

private theorem weight_perm (len : Nat → Nat) {x y : List Nat} (h : x.Perm y) :
    weight len x = weight len y := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [weight] at ih ⊢; rw [ih]
  | swap => simp [weight, Nat.mul_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem eval_times (len : Nat → Nat) (x y : Rates) :
    eval len (times x y) = eval len x * eval len y := by
  apply Polynomial.eval_times
  intro a b
  rw [keyProduct_merge, merged, weight_perm len (List.merge_perm_append _)]
  simp [weight]

/-- Count term headers and reader positions. Comparing two keys visits
at most the length of the shorter key plus the final equality test. -/
def size (p : Rates) := p.foldl (fun n t => n + t.1.length + 1) 0

/-- Charge the worst case for matching every term on one side against
every term on the other, including key comparisons. Identical lists need
just one linear comparison. -/
def fits (x y : Rates) : Bool :=
  decide (x = y) ||
    (decide (min (size x * y.length) (x.length * size y) ≤ Polynomial.workLimit) &&
      Polynomial.le x y)

theorem fits_sound {x y : Rates} (h : fits x y = true) (len : Nat → Nat) :
    eval len x ≤ eval len y := by
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨_, ok⟩
  · exact Nat.le_refl _
  · exact Polynomial.le_sound ok _

theorem eval_mono (p : Rates) {len len' : Nat → Nat} (le : ∀ i, len i ≤ len' i) :
    eval len p ≤ eval len' p := by
  have mono (is : List Nat) : weight len is ≤ weight len' is := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih => exact Nat.mul_le_mul (le i) ih
  induction p with
  | nil => exact Nat.le_refl _
  | cons t _ ih => exact Nat.add_le_add (Nat.mul_le_mul_right t.2 (mono t.1)) ih

theorem eval_congr {arity : Nat} {p : Rates} (h : Rates.scoped arity p = true)
    {len len' : Nat → Nat} (eq : ∀ i, i < arity → len i = len' i) :
    eval len p = eval len' p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨is, c⟩ := t
    simp only [Rates.scoped, List.all_cons, Bool.and_eq_true] at h
    have same : is.map len = is.map len' :=
      List.map_congr_left fun i hi => eq i (of_decide_eq_true (List.all_eq_true.mp h.1 i hi))
    simp only [eval, Polynomial.eval, weight, same]
    exact congrArg (_ + ·) (ih h.2)

private def bySize : Loan.Bound → Loan.Bound
  | .lit 1 => .size
  | x => .mul x .size

private theorem bySize_eval (x : Loan.Bound) (n : Nat) :
    (bySize x).eval n = n * x.eval n := by
  unfold bySize
  split <;> simp [Loan.Bound.eval, Nat.mul_comm]

private def term (is : List Nat) (c : Nat) : Loan.Bound :=
  is.foldr (fun _ => bySize) (.lit c)

private theorem term_eval (is : List Nat) (c n : Nat) :
    (term is c).eval n = weight (fun _ => n) is * c := by
  induction is <;> simp_all [term, weight, bySize_eval, Loan.Bound.eval, Nat.mul_assoc]

/-- Substitute the common length bound for every reader. This also gives
a bound for memory sizing when only a maximum input length is known. -/
def uniform (p : Rates) : Loan.Bound :=
  p.foldr (fun t b => (term t.1 t.2).plus b) (.lit 0)

theorem uniform_eval (p : Rates) (n : Nat) :
    (uniform p).eval n = eval (fun _ => n) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨is, c⟩ := t
    simp only [uniform, List.foldr_cons, Loan.Bound.eval_plus, term_eval, eval, Polynomial.eval] at *
    rw [ih]

theorem le_uniform (p : Rates) (ns : List Nat) {n : Nat} (le : ∀ k ∈ ns, k ≤ n) :
    atLengths ns p ≤ (uniform p).eval n := by
  rw [uniform_eval]
  apply eval_mono
  intro i
  cases h : ns[i]? with
  | none => exact Nat.zero_le _
  | some k => exact le k (List.mem_of_getElem? h)

def render (names : List String) (p : Rates) : String :=
  if p.isEmpty then "0" else
  String.intercalate " + " <| p.map fun (is, c) =>
    let factors := is.map fun i => "len(" ++ names[i]?.getD s!"#{i}" ++ ")"
    String.intercalate "*" (if c == 1 && !is.isEmpty then factors else toString c :: factors)

end Rates
end Lorenz.Stream
