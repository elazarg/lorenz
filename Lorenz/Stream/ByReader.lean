import Lorenz.Stream.Model
import Lorenz.Stream.Rates

/-! A scan multiplies its visit price by the number of possible visits.
Merges consume both readers, zips consume the shorter prefix, and row
scans divide the chosen reader length by the record width.
Counted loops multiply coefficients without introducing a reader length. -/
namespace Lorenz.Stream

/-- Inferred prices use the shorter length. For an explicit contract
we can also charge each zip to its first or second reader. Select the
reader before combining terms, since two zips can reverse their inputs. -/
inductive ZipPrice where
  | shorter
  | first
  | second

private def scanRates (zip : ZipPrice) : Scan → Rates
  | .each i _ => Rates.reader i
  | .rows i d => Rates.rows i d
  | .zip i j .. => match zip with
    | .shorter => Rates.pair i j
    | .first => Rates.reader i
    | .second => Rates.reader j
  | .merge i j .. => Rates.plus (Rates.reader i) (Rates.reader j)
  | .times k => Rates.lit k

private theorem scanRates_ok (len : Nat → Nat) (zip : ZipPrice) (s : Scan) :
    s.allowance len ≤ Rates.eval len (scanRates zip s) := by
  cases s <;> simp only [scanRates, Scan.allowance, Rates.eval_reader, Rates.eval_plus,
    Rates.eval_lit, Rates.eval_rows, Nat.le_refl]
  cases zip <;> simp [Rates.eval_pair, Rates.eval_reader, Nat.min_le_left, Nat.min_le_right]

/-- Keep a search bill logarithmic in its own reader. A capped length
can be charged to that same reader in an explicit polynomial. -/
private def loanRates (i : Nat) : Loan.Bound → Rates
  | .lit n => Rates.lit n
  | .size | .capped _ => Rates.reader i
  | .depth => Rates.bits i
  | .rows d => Rates.rows i d
  | .add a b => Rates.plus (loanRates i a) (loanRates i b)
  | .mul a b => Rates.times (loanRates i a) (loanRates i b)
  | .join a b => Rates.join (loanRates i a) (loanRates i b)

private theorem loanRates_ok (len : Nat → Nat) (i : Nat) (b : Loan.Bound) :
    b.eval (len i) ≤ Rates.eval len (loanRates i b) := by
  induction b with
  | lit | size => simp [loanRates, Loan.Bound.eval, Rates.eval_lit, Rates.eval_reader]
  | capped => rw [loanRates, Rates.eval_reader]; exact Nat.min_le_left ..
  | depth => rw [loanRates, Rates.eval_bits]; exact Nat.le_refl _
  | rows => rw [loanRates, Rates.eval_rows]; exact Nat.le_refl _
  | add _ _ h k => rw [loanRates, Rates.eval_plus]; exact Nat.add_le_add h k
  | mul _ _ h k => rw [loanRates, Rates.eval_times]; exact Nat.mul_le_mul h k
  | join _ _ h k =>
    rw [loanRates]
    exact Nat.le_trans (Nat.max_le.mpr
      ⟨Nat.le_trans h (Nat.le_max_left ..), Nat.le_trans k (Nat.le_max_right ..)⟩)
      (Rates.eval_join ..)

/-- A branch takes the larger coefficient at every product of lengths.
This can overestimate the maximum when different arms use different readers. -/
def Block.rates (work : Bool) (b : Block) (zip : ZipPrice := .shorter) : Rates :=
  match b with
  | .skip => Rates.lit 0
  | .call c => if work then loanRates c.reader c.bill else Rates.lit 0
  | .step a => Rates.lit (if work then a.cost else a.count)
  | .seq a b => Rates.plus (rates work a zip) (rates work b zip)
  | .branch g yes no => Rates.plus (Rates.lit (if work then g.cost else 0))
      (Rates.join (rates work yes zip) (rates work no zip))
  | .scan s body => Rates.plus (Rates.lit (if work then 1 else 0))
      (Rates.times (scanRates zip s)
        (Rates.plus (Rates.lit (if work then s.stepCost else 0)) (rates work body zip)))

theorem Block.rates_ok (b : Block) (work : Bool) (len : Nat → Nat) (zip : ZipPrice := .shorter) :
    b.priceAt work (Scan.allowance len) ≤ Rates.eval len (b.rates work zip) := by
  induction b with
  | skip | step => simp only [priceAt, rates, Rates.eval_lit, Nat.le_refl]
  | call c =>
    cases work
    · simp [priceAt, rates, Rates.eval_lit]
    · exact loanRates_ok len c.reader c.bill
  | seq _ _ ha hb =>
    rw [priceAt, rates, Rates.eval_plus]
    exact Nat.add_le_add ha hb
  | branch _ _ _ hy hn =>
    rw [priceAt, rates, Rates.eval_plus, Rates.eval_lit]
    apply Nat.add_le_add_left
    apply Nat.le_trans _ (Rates.eval_join ..)
    exact Nat.max_le.mpr
      ⟨Nat.le_trans hy (Nat.le_max_left ..), Nat.le_trans hn (Nat.le_max_right ..)⟩
  | scan _ _ ih =>
    rw [priceAt, rates, Rates.eval_plus, Rates.eval_lit, Rates.eval_times,
      Rates.eval_plus, Rates.eval_lit]
    exact Nat.add_le_add_left (Nat.mul_le_mul (scanRates_ok len zip _) (Nat.add_le_add_left ih _)) _

theorem Block.rates_atLengths (b : Block) (work : Bool) (rs : Readers) :
    b.priceAt work (Scan.allowance fun i => (readAt rs i).length) ≤
      Rates.atLengths (rs.map List.length) (b.rates work) := by
  have lengths : (fun i => (rs.map List.length)[i]?.getD 0) =
      (fun i => (readAt rs i).length) := by
    funext i
    simp only [List.getElem?_map, readAt]
    cases rs[i]? <;> rfl
  rw [Rates.atLengths, lengths]
  exact b.rates_ok work _

theorem Block.rates_uniform (b : Block) (work : Bool) (n : Nat) :
    (b.bound work).bound.eval n ≤ (Rates.uniform (b.rates work)).eval n := by
  rw [Formula.bound_eval, bound_priceAt, Rates.uniform_eval]
  exact b.rates_ok work _

-- Bound the unmerged terms, including surrounding reader factors.
private def loanSlots (depth : Nat) : Loan.Bound → Nat
  | .lit _ => depth + 1
  | .size | .capped _ => depth + 2
  | .depth => depth + 12
  | .rows _ => depth + 4
  | .add a b | .join a b => loanSlots depth a + loanSlots depth b
  | .mul a b => loanSlots depth a * loanSlots 0 b

/-- Bound the size before combining like terms or dropping zeros.
Each literal at depth d costs one coefficient and d length factors.
A merge can double all terms in its body, including the cost of advancing. -/
private def slots (work : Bool) (depth : Nat) : Block → Nat
  | .skip => 0
  | .step _ => depth + 1
  | .call c => if work then loanSlots depth c.bill else 0
  | .seq a b => slots work depth a + slots work depth b
  | .branch _ a b => depth + 1 + slots work depth a + slots work depth b
  | .scan (.times _) body => depth + 1 + (depth + 1 + slots work depth body)
  | .scan (.rows ..) body => depth + 1 + (depth + 4 + slots work (depth + 3) body)
  | .scan s body => depth + 1 + s.factor * (depth + 2 + slots work (depth + 1) body)

/-- First bound the traversal as for the optional width analyses. Check
the quadratic comparison budget before materializing any products. -/
def Block.rates? (work : Bool) (b : Block) : Option Rates :=
  if (b.spend 512).isNone then none else
  let k := slots work 0 b
  if k * (k + 1) ≤ Polynomial.workLimit then some (b.rates work) else none

theorem Block.rates_eq {work b p} (h : Block.rates? work b = some p) :
    b.rates work = p := by
  unfold rates? at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · contradiction

end Lorenz.Stream
