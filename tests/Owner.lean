import Lorenz.Owner.Optimize
import Lorenz.Owner.Change
import Lorenz.Owner.Prune
import Lorenz.Owner.Rollback
import Lorenz.Stream.Measured.Checkpoint
import Lorenz.Stream.Measured.Instrument
import Lorenz.Stream.Measured.Same

/-! Tests of the proposal and fallback paths. The equivalence and grant
theorems also cover scripts that the source compiler never generates. -/
open Lorenz Lorenz.Owner Lorenz.Scalar

private def value : Expr := .bin .add (.bin .mul (.var "x") (.var "y")) (.var "z")
private def repeated : Script := .reply [value,value,value,value] []

private def binds : Script → Bool
  | .bind .. => true
  | _ => false

-- Save a repeated value and retain the improvement at the transport boundary.
example : binds repeated.improve := by decide +kernel
example : repeated.improve.work < repeated.work := by decide +kernel

-- Branches may reuse a slot, and their distinct definitions stay local.
private def split : Script :=
  .branch (.var "c") repeated (.reply [] [(.lit 1,value),(.lit 2,value)])
example : (match split.share with
  | .branch _ a b => binds a && binds b
  | _ => false) = true := by decide +kernel

-- A proposed binding with this name would change the final output.
private def collision : Script := .reply [value,value,value,.var "$share0"] []
example : binds collision.share = false := by decide +kernel

private def helper : Helper where
  name := "zero"
  params := []
  inferred := 1
  run := fun _ => (0,1)
  metered := fun _ => Nat.le_refl _
  upper := 0
  bounded := fun _ => Nat.le_refl _

-- Neither an opaque helper call nor an existing binding gets rewritten.
private def external : Script := .reply [value,value,value,.call helper .nil] []
example : binds external.share = false := by decide +kernel
example : (match (Script.bind "x" (.lit 1) repeated).share with
  | .bind _ _ tail => binds tail
  | _ => true) = false := by decide +kernel

section
open Lorenz.Stream Lorenz.Stream.Measured

private def send : Block := .step (.emit (.lit 7))

-- Both arms emit the same word. One spends two more steps on a test.
private def provider (flag : Word) : Func :=
  let body := Block.branch (.cond (.lit flag)) send (.branch (.cond (.lit 1)) send .skip)
  { name := "send", target := "out", readers := ["xs"], params := [], returnsWord := false,
    body := body, work := .structural _ _ _, output := .structural _ _ _ }

example : (provider 1).run [[]] [] = (provider 0).run [[]] [] ∧
    (provider 1).cost 0 = (provider 0).cost 0 ∧
    ((provider 1).pass [[]] []).2.steps.peak = 4 ∧
    ((provider 0).pass [[]] []).2.steps.peak = 6 ∧
    samePass (provider 1) (provider 1) ∧ samePass (provider 1) (provider 0) = false :=
  by decide +kernel

example : sameArgs [.var "k",.lit 1] [.var "k",.lit 1] ∧
    sameArgs [.var "k",.lit 1] [.lit 1,.var "k"] = false ∧
    sameArgs [.var "k"] [.var "k",.lit 1] = false := by decide +kernel

-- Break skips the trailing emit and the remaining inner visits only.
private def nested : Block :=
  .scan (.each 0 "x") (.seq
    (.scan (.times 3) (.seq send (.seq (.step .stop) send)))
    (.step (.emit (.var "x"))))

example : (do
    let b ← instrument nested
    let t := Fold.exec [[3,4]] b {vars := [("len(input)",2)]}
    return (t.output.reverse,t.env "$cost",t.env "$width",t.stopped)) =
    some ([7,3,7,4],17,4,false) := by decide +kernel

private def probe (body : Block) (xs : List Word) (size : Nat := xs.length) := do
  let b ← instrument body
  let t := Fold.exec [xs] b {vars := [("len(input)",BitVec.ofNat 32 size)]}
  return (t.output.reverse,t.env "$cost",t.env "$width",t.stopped)

-- A possible outer break guards even a closed continuation. Neither this scan
-- nor a fixed repeat can use the reader length for its counters.
private def early : Block :=
  .scan (.each 0 "x") (.seq
    (.branch (.cond (.var "x")) (.step .stop) .skip)
    (.scan (.times 2) send))

example : probe early [0,2,0] 99 = some ([7,7],15,2,false) ∧
    probe early [1,0] 99 = some ([],5,0,false) ∧
    probe (.scan (.times 0) send) [] 99 = some ([],1,0,false) := by decide +kernel

-- The fixed inner visit cost folds into the outer reader coefficient.
-- Only the original eight source ticks per word remain in the loop.
private def twice : Block :=
  .scan (.each 0 "x") (.scan (.times 2) (.step (.emit (.var "x"))))

example : probe twice [] = some ([],1,0,false) ∧
    probe twice [4,5] = some ([4,4,5,5],17,4,false) ∧
    (instrument twice).map (fun b => (b.bound true).eval 64 - (b.bound true).eval 0) =
      some (8 * 64) := by decide +kernel

-- Two reader loops use the same host length, even if the source shadows it.
example : probe (.seq (.step (.assign "len(input)" (.lit 7)))
    (.scan (.each 0 "x") (.scan (.each 0 "y") (.step (.emit (.var "y"))))))
    [3,4] = some ([3,4,3,4],19,4,false) := by decide +kernel

example : (instrument (.scan (.each 1 "x") send)).isNone ∧
    (instrument (.scan (.zip 0 0 "x" "y") send)).isNone := by decide +kernel

-- When the prefix overwrites a constant after another assignment we
-- can fold the value into both uses. A read of a live word must stay.
private def updates (x : Expr) : Prefix.Bindings :=
  [("a",x), ("b",.bin .add (.var "a") (.lit 1)), ("a",.lit 9)]

example : (match Prefix.coalesce (updates (.lit 7)) with
  | [("b",.lit 8),("a",.lit 9)] => true
  | _ => false) = true := by decide +kernel

example : (Prefix.coalesce (updates (.var "x"))).length = 3 ∧
    (Prefix.coalesce [("a",.lit 0),("a",.bin .add (.var "a") (.var "n"))]).length = 1 :=
  by decide +kernel

-- A cheaper deployment maximum can hide a larger empty-input cost.
private def many := Change.direct (.scan (.each 0 "x") (.step (.assign "a" (.lit 0))))
private def once := Change.direct (.step (.assign "a" (.lit 0)))

example : ((transform once [] 64).quote [64]).steps < ((transform many [] 64).quote [64]).steps ∧
    ((transform many [] 64).quote [0]).steps < ((transform once [] 64).quote [0]).steps ∧
    many.affordable once [] 64 = false := by decide +kernel

-- Discarded scratch can be reused, but its earlier peak still counts.
private def peak (keep : Expr) (n : Nat) :=
  (checkpointWidth ["xs"] ["keep"] (.scan (.each 0 "x") send)
    (.seq (.step (.finish keep)) (.scan (.times 3) send))).bill.eval n

example : peak (.lit 0) 5 = 5 ∧ peak (.lit 0) 1 = 3 ∧
    peak (.lit 1) 5 = 8 ∧ peak (.var "keep") 5 = 8 := by decide +kernel
end

-- A repeated width test has one reachable arm after the first choice.
-- A comparison against a different amount of spare capacity stays live.
private def retry : Paths :=
  let w := Quantity.read (.var "w")
  let good := Paths.done (.atom (.lit 0)) .zero
  let enough := Paths.fork w (.lit 8) good .unsupported
  let less := Paths.fork w (.lit 7) good .unsupported
  .fork w (.lit 8) (.fork w (.lit 6) enough less) (.fork w (.lit 8) .unsupported good)

example : (match retry.prune with
  | .fork _ _ (.fork _ _ (.done ..) (.fork ..)) (.done ..) => true
  | _ => false) = true := by decide +kernel

-- A fresh empty buffer is different from the retained original. A short
-- capacity, a reserved tag and an extra payload on a retain must fail.
example : (readChoice [9] [1,0,0,0,0,0,0,0]).isSome ∧
    (readChoice [9] [5,1,0,0,0,0,0,0]).isSome ∧
    (readChoice [9] [5,0,0,0,0,0,0,0]).isNone ∧
    (readChoice [9] [3,1,0,0,0,0,0,0]).isNone ∧
    (readChoice [9] [7,5,1,0,0,0,0,0,0]).isNone ∧
    (decode [9] [1,1,0,0,0,0,0,0,8]).isNone := by decide +kernel

def main : IO Unit := pure ()
