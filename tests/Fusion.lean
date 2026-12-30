import Lorenz.Stream.Fusion.Recognize

/-! Exercise the proof boundary on raw blocks. The source parser
normally keeps private offsets and expired bindings out of scope. -/
namespace FusionTests
open Lorenz.Stream Lorenz.Stream.Fusion Lorenz.Stream.Fold Lorenz.Scalar

private def slot (key : String) : Expr := .bin .eq (.var key) (.lit 0)

private def exampleScan (action : Block) : Proposal where
  prior := .seq .skip (.step (.assign "ok" (.lit 1)))
  valid := "ok"
  guard := .var "ok"
  layout := .rows 0 "i" "j" ["x"] ["y"]
  test := slot "x"
  work := .seq .skip action

private def emit (name : String) := exampleScan (.step (.emit (.var name)))

private def test := Expr.var "$result"

private def checked (p : Proposal) (budget := Identity.limit) :=
  ((combine test (fun _ h => h) p.original).run budget).isSome

private def counterexample (p : Proposal) :=
  let run := fun b => Rule.see test (exec [[7,9]] b {vars := []})
  !checked p && run p.original != run (p.combined (slot "y"))

example : checked (emit "y") := by decide +kernel
example : checked (emit "y") 2 = false := by decide +kernel

-- For a read of x the unfused program leaks [9,9]. For a read of i
-- it leaks [2,2]. Both proposed replacements would emit [0,0].
example : counterexample (emit "x") := by decide +kernel
example : counterexample (emit "i") := by decide +kernel

-- A classifier that depends on a field updated in the processing
-- loop cannot be moved across that mutation.
private def changes : Proposal :=
  { exampleScan (.step (.assign "k" (.lit 1))) with test := .var "k" }

example : checked changes = false := by decide +kernel

private def rawCursor (a : Act) := checked (exampleScan (.step a))
example : rawCursor .leave = false := by decide +kernel
example : rawCursor (.enter ([],[])) = false := by decide +kernel
example : rawCursor (.advance (.each 0 "k")) = false := by decide +kernel

private def malformed (fields : List String) (atSlot : String) :=
  let p := {emit "y" with layout := .rows 0 "i" atSlot ["x"] fields}
  (p.check test).run Identity.limit |>.isSome

example : malformed ["y","z"] "j" = false := by decide +kernel
example : malformed ["y"] "y" = false := by decide +kernel
example : malformed ["ok"] "j" = false := by decide +kernel

-- A final predicate that reads an expired field can distinguish
-- the two schedules, even though both streams return the same word.
private def leak := Expr.bin .band test (.var "x")
example : (((emit "y").check leak).run Identity.limit).isSome = false := by decide +kernel

end FusionTests

def main : IO Unit :=
  IO.println "Checked private validation fields, cursors, aliases and comparison fuel"
