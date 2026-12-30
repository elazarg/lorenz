import Lorenz.Polynomial
import Lorenz.Loan.Compare

/-!
# Prices indexed by stream readers

A factor is the length of one reader or the shorter of two lengths.
Pairing a reader with itself gives its ordinary length. Products merge
lexicographically sorted keys, so nested scans have the same key in
either order. Soundness only needs preservation of the factors.
-/
namespace Lorenz.Stream

abbrev Factor := Nat × Nat

def Factor.eval (len : Nat → Nat) (f : Factor) := min (len f.1) (len f.2)

/-- A length takes one load. A minimum needs two loads, comparison,
branch and the chosen load. Including multiplication costs two or six
instructions respectively. -/
def Factor.size (f : Factor) := if f.1 = f.2 then 1 else 3

abbrev Rates := Polynomial (List Factor)

namespace Rates

def weight (len : Nat → Nat) (is : List Factor) : Nat := (is.map (Factor.eval len)).prod

def eval (len : Nat → Nat) (p : Rates) := Polynomial.eval (weight len) p

def atLengths (ns : List Nat) (p : Rates) := eval (fun i => ns[i]?.getD 0) p

def «scoped» (arity : Nat) (p : Rates) : Bool :=
  p.all fun t => t.1.all fun i => decide (i.1 < arity ∧ i.2 < arity)

def lit (k : Nat) : Rates := if k = 0 then [] else [([], k)]
def reader (i : Nat) : Rates := [([(i,i)], 1)]
def pair (i j : Nat) : Rates := [([(min i j, max i j)], 1)]
def plus (x y : Rates) := Polynomial.merge (·+·) x y
def join (x y : Rates) := Polynomial.merge max x y

/- The kernel can evaluate the structural fold on literal keys. Compiled
checkers use the standard library's tail-recursive merge directly. -/
private def before (x y : Factor) : Bool :=
  decide (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2)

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

/-- Replace each minimum by one of its two upper bounds. Rebuilding the
product restores key order when a reader moves past another factor. -/
private def project (right : Bool) (c : Nat) : List Factor → Rates
  | [] => [([],c)]
  | (i,j) :: xs => times (reader (if right then j else i)) (project right c xs)

private theorem project_le (len : Nat → Nat) (right : Bool) (c : Nat) (xs : List Factor) :
    weight len xs * c ≤ eval len (project right c xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons f xs ih =>
    obtain ⟨i,j⟩ := f
    rw [project, eval_times, eval_reader]
    change min (len i) (len j) * weight len xs * c ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ ih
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
          x.any (fun t => t.1.any fun f => f.1 != f.2) &&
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
      have first := le i.1
      have second := le i.2
      exact Nat.mul_le_mul (show Factor.eval len i ≤ Factor.eval len' i by
        unfold Factor.eval
        omega) ih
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
      have both := of_decide_eq_true (List.all_eq_true.mp h.1 i hi)
      simp only [Factor.eval, eq _ both.1, eq _ both.2]
    simp only [eval, Polynomial.eval, weight, same]
    exact congrArg (_ + ·) (ih h.2)

private def bySize : Loan.Bound → Loan.Bound
  | .lit 1 => .size
  | x => .mul x .size

private theorem bySize_eval (x : Loan.Bound) (n : Nat) :
    (bySize x).eval n = n * x.eval n := by
  unfold bySize
  split <;> simp [Loan.Bound.eval, Nat.mul_comm]

private def term (is : List Factor) (c : Nat) : Loan.Bound :=
  is.foldr (fun _ => bySize) (.lit c)

private theorem term_eval (is : List Factor) (c n : Nat) :
    (term is c).eval n = weight (fun _ => n) is * c := by
  induction is <;> simp_all [term, weight, Factor.eval, bySize_eval, Loan.Bound.eval, Nat.mul_assoc]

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
    let factors := is.map fun (i,j) =>
      if i = j then reader i else "min(" ++ reader i ++ "," ++ reader j ++ ")"
    String.intercalate "*" (if c == 1 && !is.isEmpty then factors else toString c :: factors)

end Rates
end Lorenz.Stream
