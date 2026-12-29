import Lorenz.Provider
import Lorenz.Verify

/-!
# Checked, source-level client promises

A header gives a minimum cell count and fixes the available steps and
frames. A result claim describes either the complete release history
or the ordered list of explicit publications.
A spending promise describes inclusive debit bounds for selected names.
The same verification rule applies after any relink.
-/
namespace Lorenz.Named
open Static Store
open Scalar.Parse (Parser pop accept expect amount)

structure Claim where
  budget : Budget
  observation : Verify.Observation := .any
  spends : SpendingGoals := []

def Claim.goal (c : Claim) : Verify.Goal :=
  ⟨c.budget.steps, c.budget.frames, c.observation, c.spends⟩

def Claim.check (c : Claim) (p : Program) (fuel : Nat) :=
  Verify.sweep p.code c.goal c.budget.cells fuel

theorem Claim.sound {c : Claim} {p : Program} {fuel stable : Nat}
    (ok : c.check p fuel = .ok stable) (cells : Nat) (room : c.budget.cells ≤ cells) :
    let b := {c.budget with cells := cells}
    let r := p.code.run sem () cells
    let final := r.2.remaining b
    p.code.admit sem () b = some r ∧
      c.goal.accepts (observations c.observation.channel p.code cells) (spending p.code cells) = true ∧
      final.cells = cells ∧ final.frames = c.budget.frames ∧ final.steps ≤ c.budget.steps ∧
      (final.steps : Int) + r.2.steps.net = c.budget.steps := by
  have h := Verify.sweep_sound ok cells room
  exact ⟨h.1,h.2,p.settled _ _ h.1⟩

private def output : Parser (List Word) := do
  expect "["
  if ← accept "]" then return []
  let mut rev := []
  for _ in [:16384] do
    let n ← pop
    let some w := Scalar.word? n | throw s!"expected 32-bit word, found '{n}'"
    rev := w :: rev
    if ← accept "]" then return rev.reverse
    expect ","
  throw "too many output words"

private def outputs : Parser (List (List Word)) := do
  expect "("
  if ← accept ")" then return []
  let mut rev := []
  for _ in [:512] do
    rev := (← output) :: rev
    if ← accept ")" then return rev.reverse
    expect ","
  throw "too many output arrays"

private def spendAmount (tag : String) : Parser Nat := do
  let literal ← pop
  let some w := Scalar.word? literal | throw s!"expected 32-bit spend for '{tag}', found '{literal}'"
  return w.toNat

private def expenses : Parser SpendingGoals := do
  unless ← accept "spends" do return []
  expect "("
  let mut costs : SpendingGoals := []
  for _ in [:64] do
    let tag ← Scalar.Parse.name
    if (costs.lookup tag).isSome then throw s!"duplicate spending claim for '{tag}'"
    expect "="
    let lo ← spendAmount tag
    let hi ← if ← accept ".." then spendAmount tag else pure lo
    costs := (tag,← liftM (SpendRange.between lo hi)) :: costs
    if ← accept ")" then return costs.reverse
    expect ","
  throw "more than 64 spending claims"

private def header : Parser (Option Claim) := do
  unless ← accept "steps" do return none
  let steps ← amount
  expect "cells"
  let cells ← amount
  if ← accept "slots" then expect "0"
  expect "frames"
  let frames ← amount
  let expected : Verify.Observation ←
    if ← accept "delivers" then pure (.exact (← outputs))
    else if ← accept "publishes" then pure (.published (← outputs))
    else pure .any
  return some ⟨⟨steps,cells,frames⟩,expected,← expenses⟩

def headerAndBody (tokens : Tokens) : Except String (Option Claim × Tokens) := do
  let (claim,body) ← header.run tokens
  -- Grant declarations precede the opening brace and contain no braces.
  -- Leave them in place for enclose, including when draw overrides steps.
  let (grants,block) := body.span (· != "{")
  if let "{" :: "draw" :: grant :: ";" :: rest := block then
    let some c := claim | throw "draw requires a pool budget"
    if grant.length > 20 then throw "draw exceeds pool steps"
    let some n := decimal? grant (separators := true) | throw "expected a numeric draw"
    if n > c.budget.steps then throw "draw exceeds pool steps"
    return (some { c with budget.steps := n }, grants ++ ("{"::rest))
  return (claim,body)

end Lorenz.Named
