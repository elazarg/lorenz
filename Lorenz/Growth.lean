import Lorenz.Project
import Lorenz.Loan.Fixed
import Lorenz.Loan.Asymptotic
import Lorenz.Stream.Fixed
import Lorenz.CLI

/-! Classify the bounds used by `price`. Only an exact charge certificate
transfers both sides of a formula's growth class to execution. -/
namespace Lorenz

namespace Named.Bill

/-- Increasing the input by a constant covers every capped reservation.
Keep the caller's linear term even for a constant offer. -/
def stepGrowth (b : Bill) : Loan.Growth :=
  (Loan.Bound.add .size b.offer.steps).growth

theorem stepGrowth_spec (b : Bill) :
    ∃ C N : Nat, 0 < C ∧ ∀ s ≥ N, b.stepGrowth.eval s ≤ C * (b.budget s).steps ∧
      (b.budget s).steps ≤ C * b.stepGrowth.eval s := by
  apply Loan.Bound.growth_between (.add .size b.offer.steps) (b.growth + 3*b.width.cap)
  · intro s
    exact Nat.le_trans (Nat.add_le_add_left (b.offer.steps.mono
      (Nat.le_add_right s (b.growAt s))) s) (Nat.le_add_right ..)
  · intro s
    have := b.width.eval_le_cap s
    have h := b.offer.steps.mono (show s + b.growAt s ≤ s + (b.growth + 3*b.width.cap)
      by unfold growAt; omega)
    simp only [budget, Loan.Bound.eval]
    omega

def cellBase (b : Bill) : Loan.Bound := .add (.mul (.lit 2) .size) (.lit b.offer.cells.peak)

theorem cellGrowth_spec (b : Bill) :
    ∃ C N : Nat, 0 < C ∧ ∀ s ≥ N, b.cellBase.growth.eval s ≤ C * (b.budget s).cells ∧
      (b.budget s).cells ≤ C * b.cellBase.growth.eval s := by
  apply Loan.Bound.growth_between b.cellBase (3*b.width.cap)
  · intro s; exact Nat.le_add_right ..
  · intro s
    have := b.width.eval_le_cap s
    simp only [cellBase, budget, Loan.Bound.eval]
    omega

end Named.Bill

namespace Modules
namespace GrowthReport
open Loan

private def usage := "expected growth FILE FN [--fixed ARRAY N]... [--at N]"

private structure Options where
  point : Option Nat := none
  fixed : List (String × Nat) := []

private def parse (arrays : List String) (o : Options) : List String → Except String Options
  | [] => pure o
  | "--at" :: n :: rest => do
    if o.point.isSome then throw "duplicate --at"
    parse arrays {o with point := some (← CLI.natural "size" n)} rest
  | "--fixed" :: key :: n :: rest => do
    if arrays.isEmpty then throw "--fixed requires a loan array or a stream reader"
    unless arrays.contains key do throw s!"unknown array or reader '{key}' for --fixed"
    if (o.fixed.lookup key).isSome then throw s!"duplicate --fixed for '{key}'"
    let len ← CLI.natural "array length" n
    parse arrays {o with fixed := (key,len) :: o.fixed} rest
  | _ => throw usage

/-- The exact charge premise quantifies over all reader slots. The
initial state gives absent slots size zero, including at positive n. -/
private def sizes (f : Loan.Func) (o : Options) : Input → Option Nat
  | .target => o.fixed.lookup f.target
  | .reader i => match f.readers[i]? with
    | some key => o.fixed.lookup key
    | none => some 0

private theorem absent_size (f : Loan.Func) (o : Options) (buf readers args) (n i : Nat)
    (outside : f.readers.length ≤ i) :
    (f.initial buf readers args).size (.reader i) = (sizes f o (.reader i)).getD n := by
  let arrays := (f.readers.zip (readers.map fun xs => xs.toArray.toSubarray)).map Prod.snd
  have short : arrays.length ≤ i := by simp [arrays]; omega
  change (arrays[i]?.getD #[].toSubarray).size = _
  rw [List.getElem?_eq_none short]
  simp [sizes, List.getElem?_eq_none outside, Subarray.size_eq, Array.toSubarray,
    Subarray.stop, Subarray.start]

private def order (x : String) : Growth → String
  | .zero => "zero"
  | .term 0 0 => "Theta(1)"
  | .term a b =>
    let factor := fun (name : String) (n : Nat) =>
      if n == 0 then [] else [if n == 1 then name else s!"{name}^{n}"]
    let factors := factor x a ++ factor s!"bits({x})" b
    "Theta(" ++ String.intercalate "*" factors ++ ")"

/-- Bound work before rendering a shared expression as a tree. A literal
takes at most one decimal digit per three bits, rounded up. -/
private def room : Bound → Nat → Option Nat
  | .add a b, fuel | .mul a b, fuel | .join a b, fuel => do
    guard (fuel ≥ 7)
    room b (← room a (fuel - 7))
  | b, fuel => do
    let cost := match b with
      | .lit n => n.log2 / 3 + 1
      | .capped k => k.log2 / 3 + 9
      | .rows d => d.log2 / 3 + 9
      | _ => 7
    guard (cost ≤ fuel)
    return fuel - cost

private def checkSize (b : Bound) : Except String Unit := do
  if (room b 16384).isNone then throw "inconclusive: growth formula too large"

private def formula (b : Bound) (x := "n") : Except String String := do
  checkSize b
  return (b.renderAs x 0).replace " " ""

private def row (o : Options) (label expr x : String) (g : Growth) (value : Nat → Nat) :
    Except String String := do
  let line := s!"{label}<={expr} growth={order x g}"
  let some n := o.point | return line
  let v := value n
  if v.log2 ≥ 16384 then throw "inconclusive: growth value too large"
  return line ++ s!" {x}={n} value={v}"

private def metric (o : Options) (label : String) (b : Bound) (x := "n") : Except String String := do
  let expr ← formula b x
  row o label expr x b.growth (fun n => b.eval n)

private def Options.pins (o : Options) : String :=
  let items := o.fixed.reverse.map fun (key,n) => s!"{key}={n}"
  "fixed=[" ++ String.intercalate "," items ++ "]"

private def loan (f : Loan.Func) (o : Options) : Except String (List String) := do
  let largest := o.fixed.foldl (fun n pair => max n pair.2) 0
  let uniform := {o with point := o.point.map (max largest)}
  let scope := if o.fixed.isEmpty then [] else
    ["expanded n bounds unfixed array lengths, " ++ o.pins]
  let exact := if f.body.fixedCost false then
    ["expanded steps are exact when each array has its indicated length"] else []
  return [s!"loan {f.name}", if o.fixed.isEmpty then "n bounds all array lengths"
    else "public n bounds every array, including fixed lengths",
    ← metric uniform "public steps" f.quote.bill] ++ scope ++
    [← metric o "expanded steps" (f.body.boundFor (sizes f o))] ++ exact

private def stream (f : Stream.Func) (o : Options) : Except String (List String) := do
  let pins := f.readers.map fun key => o.fixed.lookup key
  let allFixed := !pins.any Option.isNone
  let scope := if o.fixed.isEmpty then "n bounds all reader lengths"
    else if allFixed then "all reader lengths " ++ o.pins
    else "n bounds unfixed reader lengths, " ++ o.pins
  let charge := fun label bill detail => do
    if o.fixed.isEmpty then return ← metric o label bill
    -- A fully fixed common formula is evaluated before rendering.
    if detail.isNone && allFixed then checkSize bill
    metric o label (Stream.Fixed.publicBound pins bill detail)
  let expanded := fun work => if o.fixed.isEmpty then (f.body.bound work).bound
    else Stream.Fixed.expanded pins work f.body
  let proved ← match f.output.witness with
    | some .onExit => do
      pure [← metric o "proved width" (Stream.Fixed.expanded pins false f.body.widthShape)]
    | some _ => do pure [← charge "proved width" f.output.inferred none]
    | none => pure []
  return [s!"stream {f.name}", scope,
    ← charge "public pass_steps" f.work.bill f.stepRates,
    ← charge "public width" f.output.bill f.widthRates,
    ← metric o "expanded pass_steps" (expanded true),
    ← metric o "expanded width" (expanded false)] ++ proved

private def proc (p : Named.Procedure) (o : Options) : Except String (List String) := do
  let b := p.bill
  let q ← formula b.offer.steps
  let width := if b.width.cap == 0 then "" else s!", w=min({b.width.cap},{b.width.rate}*s+{b.width.offset})"
  let growth := if b.width.cap == 0 then "" else "+w"
  let reserve := if b.width.cap == 0 then "" else "+3*w"
  return [s!"proc {p.key}", s!"s bounds total input size, q(n)={q}{width}",
    ← row o "public steps" s!"s+q(s+{b.growth}{growth}){reserve}" "s" b.stepGrowth (fun s => (b.budget s).steps),
    ← row o "public cells" ((← formula b.cellBase "s") ++ reserve) "s" b.cellBase.growth
      (fun s => (b.budget s).cells),
    ← metric o "public frames" (.lit b.offer.frames.peak) "s"]

private def describe (d : Definition) (o : Options) : Except String (List String) := do
  match d with
  | .loan f => loan f o
  | .proc p => proc p o
  | .word f =>
    return [s!"word {f.name}", ← metric o "public steps" (.lit f.cost),
      ← metric o "expanded steps" (.lit f.inferred)]
  | .stream f => stream f o
  | .owner .. => throw "expected a function or procedure"

end GrowthReport

open GrowthReport in
def growth (root : Project) (args : List String) : Except String String := do
  let fn :: rest := args | throw usage
  let some entry := root.find? fn | throw "unknown function or procedure"
  let arrays := match entry.decl with
    | .loan f => f.target :: f.readers
    | .stream f => f.readers
    | _ => []
  let rows ← describe entry.decl (← GrowthReport.parse arrays {} rest)
  let report := String.intercalate "\n" (rows ++ ["ceiling growth alone gives no execution lower bound"])
  if report.utf8ByteSize > 65536 then throw "inconclusive: growth report exceeds 65536 bytes"
  return report

end Modules
end Lorenz
