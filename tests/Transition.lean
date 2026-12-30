import Lorenz.Plugin.Compare

/-! Compare the word sent now and the registers used on later visits. -/
namespace TransitionTests
open Lorenz.Loan Lorenz.Scalar

private def sum : Expr := .bin .add (.var "previous") (.var "delta")
private def decode : Edit :=
  .seq (.assign "delta" sum) (.assign "previous" (.var "delta"))
private def accumulate : Edit := .assign "seed" (.bin .add (.var "x") (.var "seed"))
private def emit : Expr := .bin .add (.var "seed") (.lit 0)

-- Reduce the certificate in the kernel and use its proof at arbitrary inputs.
example (a b : Env) (xs : List Word)
    (agree : ["len(buf)", "previous"].map a = ["len(src)", "seed"].map b) :
    Each.scan (decode.step "delta") a xs = Each.scan (accumulate.stepBy "x" emit) b xs :=
  ((decode.sameBy? accumulate "delta" "x" (.var "delta") emit
    ["len(buf)", "previous"] ["len(src)", "seed"]).get (by decide)).down a b xs agree

-- Leaving the seed unchanged passes every one-item test.
example (env : Env) (x : Word) :
    Each.scan (decode.step "delta") env [x] = Each.scan (Edit.skip.stepBy "delta" sum) env [x] :=
  rfl
example : (decode.sameBy? .skip "delta" "delta" (.var "delta") sum
    ["previous"] ["previous"]).isSome = false := by decide

-- A temporary used after a branch must be initialized on both paths.
private def branch (no : Edit) : Edit :=
  .branch (.var "x") (.assign "t" (.var "x")) no
private def implementsSelect (a : Edit) :=
  (a.sameBy? .skip "x" "y" (.var "t") (.select (.var "y") (.var "y") (.lit 0)) [] []).isSome

example : implementsSelect (branch (.assign "t" (.lit 0))) := by decide
example : implementsSelect (branch .skip) = false := by decide
example : (Edit.sameBy? (.assign "unused" (.var "missing")) .skip
    "x" "y" (.var "x") (.var "y") [] []).isSome = false := by decide

private def fits (a : Edit) :=
  (a.sameBy? a "x" "x" (.var "x") (.var "x") [] []).isSome

private def doubles (n : Nat) : Edit :=
  (List.range n).foldl (fun e _ =>
    .seq e (.assign "x" (.bin .add (.var "x") (.var "x")))) .skip

-- A linked helper can return a shared formula even when the call itself
-- is tiny. No inlining traversal should try to expand all its leaves.
private def linked (n : Nat) : Edit :=
  let t := (List.range n).foldl (fun x _ => Term.bin .add x x) (Term.var 0)
  let h : Helper :=
    { name := "scale", params := ["x"], inferred := n
      run := fun xs => (t.eval (values xs), n)
      metered := fun _ => Nat.le_refl _
      upper := 2^32 - 1
      bounded := fun xs => Nat.le_of_lt_succ (t.eval (values xs)).isLt
      implementation := fun _ => pure ⟨t, fun _ => rfl⟩ }
  .assign "x" (.call h (.cons (.var "x") .nil))

def limits : IO Unit := do
  unless fits (doubles 8) do throw (IO.userError "lost a small expression")
  if fits (doubles 128) then throw (IO.userError "unbounded symbolic expansion")
  unless ((linked 3).sameBy? (doubles 3) "x" "x" (.var "x") (.var "x") [] []).isSome do
    throw (IO.userError "lost a linked expression")
  if fits (linked 96) then throw (IO.userError "unbounded helper substitution")
  let shared := (List.range 96).foldl (fun e _ => Edit.seq e e) Edit.skip
  if fits shared then throw (IO.userError "unbounded traversal of a shared edit")
  let block := (List.range 96).foldl (fun b _ => Lorenz.Stream.Block.seq b b) .skip
  let word := (List.range 96).foldl (fun e _ => Expr.bin .add e e) (.lit 0)
  if Lorenz.Plugin.Compare.fits block || Lorenz.Plugin.Compare.fits (.step (.emit word)) then
    throw (IO.userError "unbounded comparison of a shared stream")

end TransitionTests

def main : IO Unit := do
  TransitionTests.limits
  IO.println "Stateful visit checks passed"
