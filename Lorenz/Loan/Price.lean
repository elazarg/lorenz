import Lorenz.Loan.Compare
import Lorenz.ScalarParse

/-! A common syntax for checked polynomial bounds. -/
namespace Lorenz.Loan.Elab
open Scalar Scalar.Parse

private def factor (atom : String → Parser α) (nested : Parser α) : Parser α := do
  match ← pop with
  | "(" =>
    let b ← nested
    expect ")"
    return b
  | t => atom t

private def productTerm (atom : String → Parser α) (mul : α → α → α)
    (nested : Parser α) : Parser α := do
  let mut b ← factor atom nested
  for _ in [:64] do
    unless ← accept "*" do return b
    b := mul b (← factor atom nested)
  throw "more than 64 factors in a step bound"

/-- Share syntax and parsing limits across uniform and per-reader budgets.
Each language supplies just the legal atoms and two operations. -/
def polynomial (atom : String → Parser α) (add mul : α → α → α) : Nat → Parser α
  | 0 => throw "step bound nested too deeply"
  | depth+1 => do
    let term := productTerm atom mul (polynomial atom add mul depth)
    let mut b ← term
    for _ in [:128] do
      unless ← accept "+" do return b
      b := add b (← term)
    throw "more than 128 terms in a step bound"

/-- Record sizes in prices are literal, positive, unsigned words. -/
def rowSize : Parser Nat := do
  let token ← pop
  let some d := decimal? token | throw s!"expected a positive record size, found '{token}'"
  unless 0 < d && d < 2^32 do throw "record size must be between 1 and 4294967295"
  return d

def term : String → Parser Bound
  | "n" => pure .size
  | "rows" => do
    expect "("
    expect "n"
    expect ","
    let d ← rowSize
    expect ")"
    return .rows d
  | "min" => do
    expect "("
    expect "n"
    expect ","
    let value ← pop
    let some k := decimal? value | throw s!"expected a nonnegative cap, found '{value}'"
    expect ")"
    return .capped k
  | "bits" => do
    expect "("
    expect "n"
    expect ")"
    return .depth
  | t => do
    let some k := decimal? t
      | throw s!"expected a nonnegative coefficient, n, bits(n), rows(n, size) or min(n, constant), found '{t}'"
    return .lit k

/-- Read a size-indexed ceiling in a loan, stream or procedure budget. -/
def ceiling : Parser Bound := do
  let b ← polynomial term Bound.add Bound.mul 32
  unless Compare.affordable b do throw "step bound exceeds polynomial comparison work limit"
  return b

end Lorenz.Loan.Elab