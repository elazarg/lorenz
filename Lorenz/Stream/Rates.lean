import Lorenz.Polynomial
import Lorenz.Loan.Compare

/-!
# Prices indexed by stream readers

A factor is a reader length, the shorter of two lengths, a bit length,
or the number of complete fixed-width rows.
Pairing a reader with itself gives its ordinary length. Products merge
lexicographically sorted keys, so nested scans have the same key in
either order. Soundness only needs preservation of the factors.
-/
namespace Lorenz.Stream

inductive Factor where
  | pair (i j : Nat)
  | bits (i : Nat)
  | rows (i d : Nat)
  deriving DecidableEq, Repr

def Factor.eval (len : Nat → Nat) : Factor → Nat
  | .pair i j => min (len i) (len j)
  | .bits i => Loan.bits (len i)
  | .rows i d => len i / d

def Factor.«scoped» (arity : Nat) : Factor → Bool
  | .pair i j => decide (i < arity ∧ j < arity)
  | .bits i | .rows i _ => decide (i < arity)

def Factor.isZip : Factor → Bool
  | .pair i j => i != j
  | _ => false

def Factor.projects : Factor → Bool
  | .rows .. => true
  | f => f.isZip

/-- A length takes one load. A minimum needs two loads, comparison,
branch and the chosen load. Including multiplication costs two or six
instructions respectively. A bit length takes 21 plus multiplication.
Allow six instructions for a row count including multiplication. -/
def Factor.size : Factor → Nat
  | .pair i j => if i = j then 1 else 3
  | .bits _ => 11
  | .rows .. => 3

abbrev Rates := Polynomial (List Factor)

namespace Rates

def weight (len : Nat → Nat) (is : List Factor) : Nat := (is.map (Factor.eval len)).prod

def eval (len : Nat → Nat) (p : Rates) := Polynomial.eval (weight len) p

def atLengths (ns : List Nat) (p : Rates) := eval (fun i => ns[i]?.getD 0) p

def «scoped» (arity : Nat) (p : Rates) : Bool :=
  p.all fun t => t.1.all (Factor.scoped arity)

def lit (k : Nat) : Rates := if k = 0 then [] else [([], k)]
def reader (i : Nat) : Rates := [([.pair i i], 1)]
def bits (i : Nat) : Rates := [([.bits i], 1)]
def rows (i d : Nat) : Rates := [([.rows i d], 1)]
def pair (i j : Nat) : Rates := [([.pair (min i j) (max i j)], 1)]
def plus (x y : Rates) := Polynomial.merge (·+·) x y
def join (x y : Rates) := Polynomial.merge max x y

/- The kernel can evaluate the structural fold on literal keys. Compiled
checkers use the standard library's tail-recursive merge directly. -/
private def before : Factor → Factor → Bool
  | .pair i j, .pair k l => decide (i < k ∨ i = k ∧ j ≤ l)
  | .bits i, .bits j => decide (i ≤ j)
  | .rows i d, .rows j e => decide (i < j ∨ i = j ∧ d ≤ e)
  | .pair .., _ | .bits _, .rows .. => true
  | _, _ => false

private def mergeHead (x : Factor) (next : List Factor → List Factor) : List Factor → List Factor
  | [] => x :: next []
  | y::ys => if before x y then x :: next (y::ys) else y :: mergeHead x next ys

private def keyProduct (xs ys : List Factor) := xs.foldr mergeHead id ys

private def merged (xs ys : List Factor) := xs.merge ys before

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
      simp only [List.foldr_cons, mergeHead, ih] at *
      rw [hy]

def times (x y : Rates) := Polynomial.times keyProduct x y

theorem eval_lit (len : Nat → Nat) (k : Nat) : eval len (lit k) = k := by
  unfold lit
  split <;> simp_all [eval, Polynomial.eval, weight]

theorem eval_reader (len : Nat → Nat) (i : Nat) : eval len (reader i) = len i := by
  simp [reader, eval, Polynomial.eval, weight, Factor.eval]

theorem eval_bits (len : Nat → Nat) (i : Nat) : eval len (bits i) = Loan.bits (len i) := by
  simp [bits, eval, Polynomial.eval, weight, Factor.eval]

theorem eval_rows (len : Nat → Nat) (i d : Nat) : eval len (rows i d) = len i / d := by
  simp [rows, eval, Polynomial.eval, weight, Factor.eval]

theorem eval_pair (len : Nat → Nat) (i j : Nat) :
    eval len (pair i j) = min (len i) (len j) := by
  rcases Nat.le_total i j with h|h
  · simp [pair, eval, Polynomial.eval, weight, Factor.eval, Nat.min_eq_left h, Nat.max_eq_right h]
  · simp [pair, eval, Polynomial.eval, weight, Factor.eval, Nat.min_eq_right h, Nat.max_eq_left h,
      Nat.min_comm]

theorem eval_plus (len : Nat → Nat) (x y : Rates) :
    eval len (plus x y) = eval len x + eval len y :=
  Polynomial.eval_add _ x y

theorem eval_join (len : Nat → Nat) (x y : Rates) :
    max (eval len x) (eval len y) ≤ eval len (join x y) :=
  Polynomial.eval_max _ x y

private theorem weight_perm (len : Nat → Nat) {x y : List Factor} (h : x.Perm y) :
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

def keySize (xs : List Factor) := (xs.map Factor.size).sum

/-- Count term headers and weighted factors. This also bounds the
number of pair comparisons including the final equality test. -/
def size (p : Rates) := p.foldl (fun n t => n + keySize t.1 + 1) 0

/-- Replace each minimum by one of its two upper bounds and each row
count by its reader length, dividing the coefficient by the stride
and rounding up. Rebuilding products restores key order. -/
private def project (right : Bool) (c : Nat) : List Factor → Rates
  | [] => [([],c)]
  | .pair i j :: xs => times (reader (if right then j else i)) (project right c xs)
  | .bits i :: xs => times (bits i) (project right c xs)
  | .rows i d :: xs => times (reader i) (project right ((c+d-1)/d) xs)

private theorem project_le (len : Nat → Nat) (right : Bool) (c : Nat) (xs : List Factor) :
    weight len xs * c ≤ eval len (project right c xs) := by
  induction xs generalizing c with
  | nil => exact Nat.le_refl _
  | cons f xs ih =>
    change Factor.eval len f * weight len xs * c ≤ _
    rw [Nat.mul_assoc]
    cases f with
    | bits i =>
      rw [project, eval_times, eval_bits]
      exact Nat.mul_le_mul_left _ (ih c)
    | rows i d =>
      rw [project, eval_times, eval_reader, Factor.eval]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ (ih _))
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_left (weight len xs) (Loan.Compare.mul_rows_le c (len i) d)
    | pair i j =>
      rw [project, eval_times, eval_reader, Factor.eval]
      apply Nat.mul_le_mul _ (ih c)
      split
      · exact Nat.min_le_right ..
      · exact Nat.min_le_left ..

/-- Keep each term if possible, otherwise try either projection. Several
terms can now share a key. Combine their coefficients before the final
comparison so that the same allowance cannot be spent twice. -/
private def relax (right : Bool) (target : Rates) : Rates → Rates
  | [] => []
  | (k,c) :: xs =>
    let term := if Polynomial.le [(k,c)] target then [(k,c)] else
      let first := project right c k
      if Polynomial.le first target then first else project (!right) c k
    plus term (relax right target xs)

private theorem relax_le (len : Nat → Nat) (right : Bool) (x y : Rates) :
    eval len x ≤ eval len (relax right y x) := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons t xs ih =>
    obtain ⟨k,c⟩ := t
    simp only [relax, eval_plus]
    apply Nat.add_le_add _ ih
    split
    · exact Nat.le_refl _
    · split <;> exact project_le _ _ _ _

/-- The original comparison gets the full work budget. On failure, each
projection order needs at most three more comparisons and three quadratic
folds over the source (two products and a sum). -/
def fits (x y : Rates) : Bool :=
  decide (x = y) ||
    let n := size x
    let work := min (n * y.length) (x.length * size y)
    decide (work ≤ Polynomial.workLimit) &&
      (Polynomial.le x y ||
        (decide (7 * work + 6 * n * (n+1) ≤ Polynomial.workLimit) &&
          x.any (fun t => t.1.any Factor.projects) &&
          (Polynomial.le (relax false y x) y || Polynomial.le (relax true y x) y)))

theorem fits_sound {x y : Rates} (h : fits x y = true) (len : Nat → Nat) :
    eval len x ≤ eval len y := by
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨_,ok | ⟨_,ok | ok⟩⟩
  · exact Nat.le_refl _
  · exact Polynomial.le_sound ok _
  · exact Nat.le_trans (relax_le len false x y) (Polynomial.le_sound ok _)
  · exact Nat.le_trans (relax_le len true x y) (Polynomial.le_sound ok _)

theorem eval_mono (p : Rates) {len len' : Nat → Nat} (le : ∀ i, len i ≤ len' i) :
    eval len p ≤ eval len' p := by
  have mono (is : List Factor) : weight len is ≤ weight len' is := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      refine Nat.mul_le_mul (show Factor.eval len i ≤ Factor.eval len' i from ?_) ih
      cases i with
      | pair a b =>
        have := le a
        have := le b
        simp only [Factor.eval]
        omega
      | bits a => exact Loan.bits_mono (le a)
      | rows a _ => exact Nat.div_le_div_right (le a)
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
    have same : is.map (Factor.eval len) = is.map (Factor.eval len') := by
      apply List.map_congr_left
      intro i hi
      have ok := List.all_eq_true.mp h.1 i hi
      cases i with
      | pair a b =>
        have both : a < arity ∧ b < arity := of_decide_eq_true ok
        simp only [Factor.eval, eq _ both.1, eq _ both.2]
      | bits a | rows a _ => rw [Factor.eval, Factor.eval, eq a (of_decide_eq_true ok)]
    simp only [eval, Polynomial.eval, weight, same]
    exact congrArg (_ + ·) (ih h.2)

private def scaleBy (y : Loan.Bound) : Loan.Bound → Loan.Bound
  | .lit 1 => y
  | x => .mul x y

private theorem scaleBy_eval (x y : Loan.Bound) (n : Nat) :
    (scaleBy y x).eval n = y.eval n * x.eval n := by
  unfold scaleBy
  split <;> simp [Loan.Bound.eval, Nat.mul_comm]

private def multiply : Factor → Loan.Bound → Loan.Bound
  | .pair .., b => scaleBy .size b
  | .bits _, b => .mul b .depth
  | .rows _ d, b => scaleBy (.rows d) b

private theorem multiply_eval (f : Factor) (x : Loan.Bound) (n : Nat) :
    (multiply f x).eval n = f.eval (fun _ => n) * x.eval n := by
  cases f <;> simp [multiply, scaleBy_eval, Factor.eval, Loan.Bound.eval, Nat.mul_comm]

private def term (is : List Factor) (c : Nat) : Loan.Bound :=
  is.foldr multiply (.lit c)

private theorem term_eval (is : List Factor) (c n : Nat) :
    (term is c).eval n = weight (fun _ => n) is * c := by
  induction is <;> simp_all [term, weight, multiply_eval, Loan.Bound.eval, Nat.mul_assoc]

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
    let reader := fun (i : Nat) => "len(" ++ names[i]?.getD s!"#{i}" ++ ")"
    let factors := is.map fun
      | .pair i j => if i = j then reader i else "min(" ++ reader i ++ "," ++ reader j ++ ")"
      | .bits i => "bits(" ++ reader i ++ ")"
      | .rows i d => "rows(" ++ reader i ++ "," ++ toString d ++ ")"
    String.intercalate "*" (if c == 1 && !is.isEmpty then factors else toString c :: factors)

end Rates
end Lorenz.Stream
