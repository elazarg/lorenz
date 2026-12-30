import Lorenz.Stream.Model
import Lorenz.Stream.Rates

/-! A scan multiplies the price of one visit by the length of its
reader. Merges consume both readers. For zip, the first reader bounds
the number of pairs even when the second one runs out first. Counted
loops multiply coefficients without introducing a reader length. -/
namespace Lorenz.Stream

private def scanRates : Scan → Rates
  | .each i _ | .zip i .. => Rates.reader i
  | .merge i j .. => Rates.plus (Rates.reader i) (Rates.reader j)
  | .times k => Rates.lit k

private theorem scanRates_eval (len : Nat → Nat) (s : Scan) :
    Rates.eval len (scanRates s) = s.allowance len := by
  cases s <;> simp only [scanRates, Scan.allowance, Rates.eval_reader, Rates.eval_plus, Rates.eval_lit]

/-- A branch takes the larger coefficient at every product of lengths.
This can overestimate the maximum when different arms use different readers. -/
def Block.rates (work : Bool) : Block → Rates
  | .skip => Rates.lit 0
  | .step a => Rates.lit (if work then a.cost else a.count)
  | .seq a b => Rates.plus (rates work a) (rates work b)
  | .branch g yes no => Rates.plus (Rates.lit (if work then g.cost else 0))
      (Rates.join (rates work yes) (rates work no))
  | .scan s body => Rates.plus (Rates.lit (if work then 1 else 0))
      (Rates.times (scanRates s)
        (Rates.plus (Rates.lit (if work then s.stepCost else 0)) (rates work body)))

theorem Block.rates_ok (b : Block) (work : Bool) (len : Nat → Nat) :
    b.priceAt work (Scan.allowance len) ≤ Rates.eval len (b.rates work) := by
  induction b with
  | skip | step => simp only [priceAt, rates, Rates.eval_lit, Nat.le_refl]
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
    rw [priceAt, rates, Rates.eval_plus, Rates.eval_lit, Rates.eval_times, scanRates_eval,
      Rates.eval_plus, Rates.eval_lit]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _)) _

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

/-- Bound the size before combining like terms or dropping zeros.
Each literal at depth d costs one coefficient and d reader indices.
A merge can double all terms in its body, including the cost of advancing. -/
private def slots (depth : Nat) : Block → Nat
  | .skip => 0
  | .step _ => depth + 1
  | .seq a b => slots depth a + slots depth b
  | .branch _ a b => depth + 1 + slots depth a + slots depth b
  | .scan (.times _) body => depth + 1 + (depth + 1 + slots depth body)
  | .scan s body => depth + 1 + s.factor * (depth + 2 + slots (depth + 1) body)

/-- First bound the traversal as for the optional width analyses. Check
the quadratic comparison budget before materializing any products. -/
def Block.rates? (work : Bool) (b : Block) : Option Rates :=
  if (b.spend 512).isNone then none else
  let k := slots 0 b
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
