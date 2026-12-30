import Lorenz.Stream.Model

/-! Fix selected reader lengths and vary the others together. Each
specialization preserves the value of its ceiling at every size, including
zero. Products stay factored and branches keep their pointwise maximum. -/
namespace Lorenz.Stream.Fixed
open Loan (Bound)

variable (pins : List (Option Nat))

def lengths (n : Nat) := pins.map (·.getD n)

private def pin (i : Nat) : Option Nat := pins[i]?.getD (some 0)

private theorem pin_eval (i n : Nat) :
    (pin pins i).getD n = (lengths pins n)[i]?.getD 0 := by
  simp only [pin, lengths, List.getElem?_map]
  cases pins[i]? with
  | none => rfl
  | some x => cases x <;> rfl

/-- An unpinned reader in a zip can be shorter than its fixed partner.
Keep that minimum for concrete prices, including when n is zero. -/
private def pair (i j : Nat) : Bound :=
  match pin pins i, pin pins j with
  | some 0, _ | _, some 0 => .lit 0
  | some a, some b => .lit (min a b)
  | some k, none | none, some k => .capped k
  | none, none => .size

private def factor : Factor → Bound
  | .pair i j => pair pins i j
  | .bits i =>
    match pin pins i with
    | some k => .lit (Loan.bits k)
    | none => .depth
  | .rows i d =>
    match pin pins i with
    | some k => .lit (k / d)
    | none => .rows d

private theorem factor_eval (f : Factor) (n : Nat) :
    (factor pins f).eval n = Factor.eval (fun i => (lengths pins n)[i]?.getD 0) f := by
  cases f with
  | pair i j =>
    rw [Factor.eval, ← pin_eval, ← pin_eval, factor]
    unfold pair
    split <;> simp [Bound.eval, Nat.min_comm, *]
  | bits i | rows i _ =>
    rw [Factor.eval, ← pin_eval, factor]
    cases pin pins i <;> rfl

private def product : Bound → Bound → Bound
  | .lit 0, _ | _, .lit 0 => .lit 0
  | .lit 1, y | y, .lit 1 => y
  | .lit a, .lit b => .lit (a*b)
  | x, y => .mul x y

private theorem product_eval (x y : Bound) (n : Nat) :
    (product x y).eval n = x.eval n * y.eval n := by
  unfold product
  split <;> simp [Bound.eval]

private def visits : Scan → Bound
  | .each i _ => factor pins (.pair i i)
  | .zip i j .. => factor pins (.pair i j)
  | .merge i j .. => (factor pins (.pair i i)).plus (factor pins (.pair j j))
  | .times k => .lit k
  | .rows i d => factor pins (.rows i d)

private theorem visits_eval (s : Scan) (n : Nat) :
    (visits pins s).eval n = s.allowance (fun i => (lengths pins n)[i]?.getD 0) := by
  cases s <;> simp [visits, Scan.allowance, factor_eval, Factor.eval, Bound.eval]

private def bill (work : Bool) (c : ReadCall) : Bound :=
  if work then
    match pin pins c.reader with
    | some n => .lit (c.bill.eval n)
    | none => c.bill
  else .lit 0

private theorem bill_eval (work : Bool) (c : ReadCall) (n : Nat) :
    (bill pins work c).eval n =
      if work then c.bill.eval ((lengths pins n)[c.reader]?.getD 0) else 0 := by
  rw [← pin_eval]
  cases work <;> cases h : pin pins c.reader <;> simp [bill,h,Bound.eval]

/-- Specialize the structural price directly so a branch scanning
different readers in its two arms still pays for only the larger arm. -/
def expanded (work : Bool) : Block → Bound
  | .skip => .lit 0
  | .call c => bill pins work c
  | .step a => .lit (if work then a.cost else a.count)
  | .seq a b => (expanded work a).plus (expanded work b)
  | .branch g a b => (Bound.lit (if work then g.cost else 0)).plus
      ((expanded work a).choice (expanded work b))
  | .scan s b =>
    let each := (Bound.lit (if work then s.stepCost else 0)).plus (expanded work b)
    (product each (visits pins s)).plus (.lit (if work then 1 else 0))

theorem expanded_eval (work : Bool) (b : Block) (n : Nat) :
    (expanded pins work b).eval n =
      b.priceAt work (Scan.allowance fun i => (lengths pins n)[i]?.getD 0) := by
  induction b <;> simp_all only [expanded, Block.priceAt, Bound.eval_plus, Bound.eval_choice,
    Bound.eval, product_eval, visits_eval, bill_eval, Nat.mul_comm, Nat.add_comm]
  rfl

/-- Absorb fixed factors into the coefficient regardless of reader order. -/
private def term : List Factor → Nat → Bound
  | [], c => .lit c
  | i::is, c =>
    match factor pins i with
    | .lit k => term is (c*k)
    | x => product (term is c) x

private theorem term_eval (is : List Factor) (c n : Nat) :
    (term pins is c).eval n =
      Rates.weight (fun i => (lengths pins n)[i]?.getD 0) is * c := by
  induction is generalizing c with
  | nil => simp [term, Rates.weight, Bound.eval]
  | cons i is ih =>
    simp only [term, Rates.weight, List.map_cons, List.prod_cons] at *
    rw [← factor_eval]
    split <;> simp_all only [product_eval, Bound.eval, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem longest (n : Nat) :
    (lengths pins n).foldr max 0 = if pins.any Option.isNone then
      max n ((lengths pins 0).foldr max 0) else (lengths pins 0).foldr max 0 := by
  unfold lengths
  induction pins with
  | nil => simp
  | cons x xs ih =>
    cases h : xs.any Option.isNone <;> cases x <;> simp [ih, h] <;> omega

/-- A common ceiling still charges the longest reader, even when its
length is fixed. Bit lengths and row counts are both monotone. -/
private def atLeast (m : Nat) : Bound → Bound
  | .lit c => .lit c
  | .size => Bound.size.choice (.lit m)
  | .depth => Bound.depth.choice (.lit (Loan.bits m))
  | .capped k => if k ≤ m then .lit k else (Bound.capped k).choice (.lit m)
  | .rows d => (Bound.rows d).choice (.lit (m / d))
  | .add a b => .add (atLeast m a) (atLeast m b)
  | .mul a b => .mul (atLeast m a) (atLeast m b)
  | .join a b => .join (atLeast m a) (atLeast m b)

private theorem atLeast_eval (m : Nat) (b : Bound) (n : Nat) :
    (atLeast m b).eval n = b.eval (max n m) := by
  induction b <;> simp_all only [atLeast, Bound.eval, Bound.eval_choice]
  · rcases Nat.le_total n m with le|le
    · rw [Nat.max_eq_right le, Nat.max_eq_right (Loan.bits_mono le)]
    · rw [Nat.max_eq_left le, Nat.max_eq_left (Loan.bits_mono le)]
  · split <;> simp only [Bound.eval_choice, Bound.eval] <;> omega
  · rcases Nat.le_total n m with le|le
    · rw [Nat.max_eq_right le, Nat.max_eq_right (Nat.div_le_div_right le)]
    · rw [Nat.max_eq_left le, Nat.max_eq_left (Nat.div_le_div_right le)]

def publicBound (bill : Bound) : Option Rates → Bound
  | none =>
    let m := (lengths pins 0).foldr max 0
    if pins.any Option.isNone then atLeast m bill else .lit (bill.eval m)
  | some p => p.foldr (fun t b => (term pins t.1 t.2).plus b) (.lit 0)

theorem publicBound_eval (bill : Bound) (detail : Option Rates) (n : Nat) :
    (publicBound pins bill detail).eval n = amount bill detail (lengths pins n) := by
  cases detail with
  | none =>
    rw [publicBound, amount, longest pins n]
    dsimp only
    split <;> simp only [atLeast_eval, Bound.eval]
  | some p =>
    induction p with
    | nil => rfl
    | cons t ts ih =>
      simp only [publicBound, List.foldr_cons, Bound.eval_plus, term_eval,
        amount, Rates.atLengths, Rates.eval, Polynomial.eval] at *
      rw [ih]

end Lorenz.Stream.Fixed
