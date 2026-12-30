import Lorenz.Loan.Price
import Lorenz.Stream.ByReader
import Lorenz.Stream.Width

/-!
# Public prices by reader

A bound using `len(a)` is resolved against the stream's own formal readers.
It is saved by position, so a substitute may rename them. The existing
single-variable price is the special case when all lengths equal `n`.
-/
namespace Lorenz.Stream.Budget
open Scalar Scalar.Parse

inductive Ceiling where
  | common (b : Loan.Bound)
  | readers (rates : Rates)

private structure Part where
  value : Loan.Bound
  named : Bool
  common : Bool
  expand : Polynomial.Expand (List Nat)

private def atom (readers : List String) (t : String) : Parser Part := do
  if t == "len" then
    expect "("
    let k ← name
    let some i := readers.idxOf? k | throw s!"expected a reader in stream price, found '{k}'"
    expect ")"
    return ⟨.size,true,false,fun f => some (Rates.reader i, f)⟩
  let term ← Loan.Elab.term t
  match term with
  | .lit k => return ⟨term,false,false,fun f => some (Rates.lit k, f)⟩
  | _ => return ⟨term,false,true,fun _ => none⟩

private def combine (multiply : Bool) (a b : Part) : Part :=
  let op := if multiply then Rates.times else Rates.plus
  let term := if multiply then Loan.Bound.mul else Loan.Bound.add
  ⟨term a.value b.value, a.named || b.named, a.common || b.common, fun f => do
    let (r, rest) ← Polynomial.combine op multiply a.expand b.expand f
    guard (Rates.size r ≤ 512)
    return (r,rest)⟩

def ceiling (readers : List String) : Parser Ceiling := do
  let p ← Loan.Elab.polynomial (atom readers) (combine false) (combine true) 32
  if p.named then
    if p.common then throw "use either reader lengths or n and bits(n) within one price"
    let some (terms,_) := p.expand Polynomial.workLimit
      | throw "reader price exceeds polynomial comparison work limit"
    unless Loan.Compare.affordable (Rates.uniform terms) do
      throw "uniform reader price exceeds polynomial comparison work limit"
    return .readers terms
  unless Loan.Compare.affordable p.value do throw "step bound exceeds polynomial comparison work limit"
  return .common p.value

/-- Check all length vectors, including those with empty readers. -/
private def check (fn : String) (names : List String) (b : Block) (work : Bool) (p : Rates) :
    Except String (RateQuote b work names.length (Rates.uniform p)) := do
  let metric := if work then "pass step" else "width"
  let actual ← match h : b.rates? work with
    | none => throw s!"cannot bound '{fn}' {metric} within the reader analysis work limit"
    | some a => pure (⟨a, Block.rates_eq h⟩ : {x // b.rates work = x})
  if keys : Rates.scoped names.length p = true then
    if fits : Rates.fits actual.val p = true then
      return ⟨p, keys, rfl, fun len => by
        have priced := b.rates_ok work len
        rw [actual.property] at priced
        exact Nat.le_trans priced (Rates.fits_sound fits len)⟩
    throw s!"cannot prove '{fn}' {metric} estimate {Rates.render names actual.val} ≤ {Rates.render names p}"
  throw "reader index outside stream signature"

private def uniform {b work arity bill} (q : RateQuote b work arity bill) :
    Loan.Quote (b.bound work).bound where
  bill := bill
  valid n := by
    rw [Formula.bound_eval, Block.bound_priceAt, ← q.same, Rates.uniform_eval]
    exact q.covers _

def steps (fn : String) (readers : List String) (body : Block) (policy : StepPolicy Ceiling) :
    Except String ((q : Loan.Quote (body.bound true).bound) ×
      Option (RateQuote body true readers.length q.bill)) := do
  let inferred := Loan.Quote.exact (body.bound true).bound
  match policy with
  | .infer => return ⟨inferred, none⟩
  | .check (.common b) | .publish (.common b) =>
    if ok : inferred.bill.fits b = true then
      if let .publish _ := policy then return ⟨inferred.publish b ok, none⟩
      return ⟨inferred, none⟩
    throw s!"cannot prove '{fn}' pass step estimate {inferred.bill} ≤ {b}"
  | .check (.readers p) | .publish (.readers p) =>
    let proof ← check fn readers body true p
    if let .publish _ := policy then return ⟨uniform proof, some proof⟩
    return ⟨inferred, none⟩

def width (fn : String) (readers params : List String) (body : Block) (limit : Option Ceiling) :
    Except String ((q : Width readers params body) ×
      Option (RateQuote body false readers.length q.bill)) := do
  match limit with
  | none => return ⟨Width.infer readers params body, none⟩
  | some (.common w) =>
    let some q := Width.publish? readers params body w
      | throw s!"cannot prove '{fn}' width estimate {(body.bound false).bound} ≤ {w}"
    return ⟨q.val, none⟩
  | some (.readers p) =>
    let proof ← check fn readers body false p
    return ⟨{ inferred := (body.bound false).bound, quote := uniform proof,
              valid := (Width.structural readers params body).valid }, some proof⟩

end Lorenz.Stream.Budget
