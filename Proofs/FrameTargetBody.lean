import Proofs.FrameTargetReplay

/-!
# Verify the two scans of the report generator

Name the fragments of the parsed program so the zero-counting and
framing loops can be proved independently of the resource guards.
-/
namespace Lorenz.Library.FrameTarget
open Lorenz.Stream Lorenz.Stream.Fold Scalar

namespace Code
local infixl:65 " ;; " => Block.seq

def set (key : String) (e : Expr) : Block := .step (.assign key e)
def emit (e : Expr) : Block := .step (.emit e)
def branch (g : Expr) (yes : Block) (no : Block := .skip) := Block.branch (.cond g) yes no

def init := Block.skip ;; set "n" (.var "len(payload)") ;; set "paid" (.lit 0)
def minimum : Expr := .bin .band
  (.bin .band (.bin .ge (.var "space") (.bin .add (.var "n") (.lit 3)))
    (.bin .ge (.var "depth") (.lit 2)))
  (.bin .ge (.var "fuel") (.bin .add (.lit 29) (.bin .mul (.lit 17) (.var "n"))))

def count := Block.skip ;; branch (.bin .eq (.var "x") (.lit 0))
  (.skip ;; set "zeros" (.bin .add (.var "zeros") (.lit 1)))

def measured := Block.skip ;; set "zeros" (.lit 0) ;; .scan (.each 0 "x") count

def cost (base a b : Word) : Expr :=
  .bin .add (.bin .add (.lit base) (.bin .mul (.lit a) (.var "n")))
    (.bin .mul (.lit b) (.var "zeros"))

def size := measured ;;
  set "m" (.bin .add (.bin .add (.var "n") (.var "zeros")) (.lit 2)) ;;
  set "cut" (.bin .add (.bin .add (.var "n") (.lit 2)) (.var "m")) ;;
  set "path" (.lit 0) ;; set "draw" (cost 29 17 4) ;;
  set "peak" (.bin .add (.var "n") (.lit 3)) ;; set "refund" (.lit 0)

def fail := Block.skip ;; set "path" (.lit 1) ;;
  set "refund" (.bin .sub (.var "m") (.lit 1))

def retry := Block.skip ;; set "path" (.lit 2) ;;
  set "draw" (.bin .add (.bin .add (.bin .add (.var "draw") (.lit 11))
    (.bin .mul (.lit 8) (.var "n"))) (.bin .mul (.lit 2) (.var "zeros"))) ;;
  set "peak" (.var "cut")

def direct := Block.skip ;; set "path" (.lit 3) ;;
  set "peak" (.bin .add (.var "cut") (.lit 1))

def reserve := Block.skip ;; set "draw" (cost 34 18 5) ;;
  branch (.bin .lt (.var "space") (.var "cut")) fail
    (.skip ;; branch (.bin .eq (.var "space") (.var "cut")) retry direct)

def priced := size ;; branch (.bin .le (.var "m") (.lit 4096)) reserve

def stuff := Block.skip ;;
  branch (.bin .eq (.var "x") (.lit 0)) (.skip ;; emit (.lit 0)) ;; emit (.var "x")

def wire := Block.skip ;; .scan (.each 0 "x") stuff ;; emit (.lit 0) ;; emit (.lit 1)

def header := Block.skip ;; set "paid" (.lit 1) ;;
  emit (.var "path") ;; emit (.var "m") ;; emit (.var "draw") ;;
  emit (.bin .sub (.var "draw") (.var "refund")) ;; emit (.var "peak")

def success := header ;; branch (.bin .ge (.var "path") (.lit 2)) wire
def finish := priced ;; branch (.bin .ge (.var "fuel") (.var "draw")) success
def body := init ;; branch minimum finish ;; set "$result" (.var "paid")
end Code

theorem checked : entry.provider.body = Code.body := by kernel_rfl

abbrev word := BitVec.ofNat 32

private abbrev Snapshot := Word × Word × Word × Word × Word × List Word

private def snapshot (e : Env) (out : List Word) : Snapshot :=
  (e "zeros", e "n", e "space", e "fuel", e "paid", out)

private def increment (s : Snapshot) (x : Word) : Snapshot :=
  (if x = 0 then s.1 + 1 else s.1, s.2)

open scoped Fold.Steps in
private theorem increments (rs : Readers) :
    Fold.Implements rs "x" Code.count snapshot increment := by
  intro f x k
  by_cases h : x = 0#32 <;>
    simp [Code.count,Code.branch,Code.set,observe,snapshot,increment,h,flag]

private theorem counted (xs : List Word) (s : Snapshot) :
    xs.foldl increment s = (s.1 + word (xs.count 0), s.2) := by
  induction xs generalizing s with
  | nil => simp [word]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : x = 0#32 <;>
      simp [h,increment,word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm]

/-- The counting scan preserves all registers needed by the guards and
writes nothing. Each payload word contributes zero or one to the count. -/
theorem measured (xs : List Word) (f : Frame) :
    let t := exec [xs] Code.measured f
    t.env "zeros" = word (xs.count 0) ∧ t.env "n" = f.env "n" ∧
      t.env "space" = f.env "space" ∧ t.env "fuel" = f.env "fuel" ∧
      t.env "paid" = f.env "paid" ∧ t.output = f.output := by
  have seen := scanned (increments [xs]) rfl 0 (f.write "zeros" 0) 0
  change observe snapshot (exec [xs] Code.measured f) =
    xs.foldl increment (observe snapshot (f.write "zeros" 0)) at seen
  rw [counted] at seen
  simpa [observe,snapshot,Frame.env_write,output_write] using seen

private def push (s : Registers) (x : Word) : Registers :=
  (s.1,(Frames.escape x).reverse ++ s.2)

open scoped Fold.Steps in
private theorem stuffs (rs : Readers) :
    Fold.Implements rs "x" Code.stuff (register "paid") push := by
  intro f x k
  by_cases h : x = 0#32 <;>
    simp [Code.stuff,Code.branch,Code.emit,observe,register,Frame.output,push,Frames.escape,h,flag]

private theorem packed (xs : List Word) (s : Registers) :
    xs.foldl push s = (s.1,(xs.flatMap Frames.escape).reverse ++ s.2) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,push]

def result (f : Frame) := (f.output.reverse,f.env "paid")

/-- Exactly the library framing function, appended after any header. -/
theorem framed (xs : List Word) (f : Frame) :
    result (exec [xs] Code.wire f) = (f.output.reverse ++ Frames.frame xs,f.env "paid") := by
  let t := exec [xs] (.scan (.each 0 "x") Code.stuff) f
  have out : (t.env "paid",t.output) =
      xs.foldl push (f.env "paid",f.output) := scanned (stuffs [xs]) rfl 0 f 0
  rw [packed,Prod.mk.injEq] at out
  change (((t.sink.push 0).push 1).data.reverse,t.env "paid") = _
  rw [Sink.push_data,Sink.push_data]
  change ((1 :: 0 :: t.output).reverse,_) = _
  simp [out.1,out.2,Frames.frame]

end Lorenz.Library.FrameTarget
