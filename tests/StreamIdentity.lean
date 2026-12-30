import Lorenz.Stream.Identity
import Lorenz.Stream.Sound

/-! Prove the positive cases for all readers and exhibit different
outputs for the rejected raw blocks, independently of parser scope. -/
namespace LocalScanTests
open Lorenz.Stream Lorenz.Scalar

private def program (body : Block) : Func where
  name := "walk"
  target := "out"
  readers := ["left","right"]
  params := []
  returnsWord := true
  body := body
  work := .structural _ _ _
  output := .structural _ _ _

private def each (i : Nat) (x : String) (body : Block) := Block.scan (.each i x) body
private def emit (x : String) := Block.step (.emit (.var x))

private def scans (x y : String) := program <|
  .seq (each 0 x (emit x)) (each 1 y (emit y))

example (rs : Readers) (args : List Word) :
    (scans "x" "x").run rs args = (scans "y" "z").run rs args :=
  ((Identity.check? (scans "x" "x") (scans "y" "z")).get
    (by decide +kernel)).down.2.2 rs args

private def reject (a b : Func) (rs : Readers) :=
  (Identity.check? a b).isNone && a.run rs [] != b.run rs []

-- A zero-trip second loop exposes an older word only on one side.
private def stale (x y : String) := program <|
  .seq (each 0 x .skip) (.seq (each 1 y .skip) (emit y))

example : reject (stale "x" "x") (stale "y" "z") [[7],[]] := by decide +kernel

-- A hidden binding cannot be read before its visit.
private def early (x y : String) := program <|
  .seq (each 0 x .skip) (.seq (emit y) (each 1 y .skip))

example : reject (early "x" "x") (early "y" "z") [[7],[3]] := by decide +kernel

-- A simultaneous nested slot is still live on return from the inner loop.
private def aliasing (x y : String) := program <|
  each 0 x (.seq (each 1 y .skip) (emit x))

example : reject (aliasing "x" "x") (aliasing "y" "z") [[7],[3]] := by decide +kernel
example : reject (aliasing "" "") (aliasing "y" "z") [[7],[3]] := by decide +kernel

end LocalScanTests

/-! Compare raw blocks with arbitrary initial slots, including programs
whose uninitialized reads the source parser would reject. -/
namespace PolarityTests
open Lorenz.Stream Lorenz.Scalar

private def program (body : Block) : Func where
  name := "route"
  target := "dst"
  readers := ["data","data"]
  params := ["slot","slot"]
  returnsWord := true
  body := body
  work := .structural _ _ _
  output := .structural _ _ _

private def setFlag (neg : Bool) : Block :=
  .step (.assign "slot" (.lit (flag (!neg))))

private def checkFlag (neg : Bool) : Block :=
  let x := Expr.var "slot"
  .branch (.cond (if neg then .bin .eq x (.lit 0) else x)) (.step (.emit (.lit 7))) .skip

private def pair (b : Bool → Block) :=
  Identity.check? (program (b false)) (program (b true))

private def both (neg : Bool) : Block :=
  .seq (.branch (.cond (.var "len(data)")) (setFlag neg) (setFlag (!neg))) (checkFlag neg)

-- Even short argument lists and duplicate headers are allowed. Both
-- branches establish the fact without assuming anything about the slot.
example (rs : Readers) (args : List Word) :
    (program (both false)).run rs args = (program (both true)).run rs args :=
  ((pair both).get (by decide +kernel)).down.2.2 rs args

private def rejects (b : Bool → Block) (rs : Readers := []) :=
  (pair b).isSome == false &&
    (program (b false)).run rs [] != (program (b true)).run rs []

-- Every rejected pair below also has a concrete separating execution.
example : rejects (fun n => .seq (checkFlag n) (setFlag n)) := by decide +kernel
example : rejects (fun n => .seq (.scan (.each 0 "x") (setFlag n)) (checkFlag n)) := by
  decide +kernel
example : rejects (fun n =>
    .seq (.branch (.cond (.var "len(data)")) (setFlag n) .skip) (checkFlag n)) := by
  decide +kernel
example : rejects (fun n => .seq (setFlag n)
    (.seq (.scan (.each 0 "slot") .skip) (checkFlag n))) [[0]] := by decide +kernel
example : rejects (fun n => .seq (setFlag n)
    (.seq (.step (.assign "$result" (.var "slot"))) (checkFlag n))) := by decide +kernel
example : rejects (fun n => .seq (setFlag (!n))
    (.seq (.step (.countDown "slot")) (checkFlag n))) := by decide +kernel

example : rejects (fun n => .seq (setFlag n)
    (.branch (.probe 0 (.lit 0) "slot") (checkFlag n) .skip)) [[0]] := by decide +kernel
example : rejects (fun n =>
    .seq (.scan (.times 1) (.seq (.step .stop) (setFlag n))) (checkFlag n)) := by
  decide +kernel

-- Implicitly observing the return slot must rule it out as a private flag.
example : rejects (fun n =>
    let result := Expr.var "$result"
    .seq (.step (.assign "$result" (.lit (flag (!n)))))
      (.branch (.cond (if n then .unary .not result else result)) .skip .skip)) := by
  decide +kernel

end PolarityTests

def main : IO Unit := IO.println "Checked loop scopes, private flags and distinguishing inputs"
