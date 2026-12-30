import Proofs.TopKSource

/-!
# The threshold search in selectTop

A scan counts every reading at or above the trial threshold. The unsigned
comparison with k is exact whenever the input length fits a word. The outer
loop then implements the 32 successive bit tests of the selection model.
-/
namespace Lorenz.Library.TopK
open Lorenz.Stream Lorenz.Stream.Fold Scalar

private def countVisit : Block :=
  .seq .skip (.step (.assign "count" (.bin .add (.var "count")
    (.bin .ge (.var "x") (.var "probe")))))

private def prepareTrial : Block :=
  .seq (.seq .skip (.step (.assign "probe" (.bin .bor (.var "floor") (.var "bit")))))
    (.step (.assign "count" (.lit 0)))

private def promote : Block :=
  .branch (.cond (.bin .ge (.var "count") (.var "k")))
    (.seq .skip (.step (.assign "floor" (.var "probe")))) .skip

private def shift : Block :=
  .step (.assign "bit" (.bin .shr (.var "bit") (.lit 1)))

private def tryBit : Block :=
  .seq (.seq (.seq prepareTrial (.scan (.each 0 "x") countVisit)) promote) shift

def findCut : Block := .scan (.times 32) tryBit

private def Searching (start : Frame) (e : Env) (s : Sink) (p : Word × Word) : Prop :=
  e "floor" = p.1 ∧ e "bit" = p.2 ∧ e "k" = start.env "k" ∧
  e "requested" = start.env "requested" ∧ s = start.sink

private def Counting (start : Frame) (p : Word × Word) (e : Env) (s : Sink) (n : Word) : Prop :=
  e "count" = n ∧ e "probe" = p.1 ||| p.2 ∧ Searching start e s p

private def increment (q n x : Word) : Word × Bool :=
  (n + flag (decide (q ≤ x)),false)

open scoped Fold.Steps in
private theorem count_step (xs : List Word) (start : Frame) (p : Word × Word) :
    ImplementsUntil [xs] "x" countVisit (Counting start p) (increment (p.1 ||| p.2)) := by
  rintro f n x k live ⟨cnt,q,lo,bit,hk,req,sink⟩
  simp [countVisit, Counting, increment, Searching, cnt, q, lo, bit, hk, req, sink, live]

private theorem tally (q : Word) (xs : List Word) (n : Word) :
    foldUntil (increment q) n xs = n + BitVec.ofNat 32 (above xs q) := by
  induction xs generalizing n with
  | nil => simp [foldUntil, above]
  | cons x xs ih =>
    simp only [foldUntil, increment, Bool.false_eq_true, ite_false, ih, above,
      List.countP_cons, BitVec.ofNat_add, BitVec.add_assoc]
    by_cases h : q ≤ x <;> simp [flag, h, BitVec.add_comm]

private theorem trial (xs : List Word) (f : Frame) :
    exec [xs] tryBit f = exec [xs] shift (exec [xs] promote
      (exec [xs] (.scan (.each 0 "x") countVisit) (exec [xs] prepareTrial f))) := by
  have a : prepareTrial.exits = false := rfl
  have b : promote.exits = false := rfl
  simp [tryBit, exec_seq, Block.exits, a, b]

open scoped Fold.Steps in
private theorem search_step (xs : List Word) (start : Frame) (small : xs.length < 2^32) :
    Repeats [xs] tryBit (Searching start)
      (fun p => (probe xs (start.env "k").toNat p, false)) := by
  intro f p live inv
  let a := exec [xs] prepareTrial f
  let t := exec [xs] (.scan (.each 0 "x") countVisit) a
  have init : Counting start p a.env a.sink 0 := by
    obtain ⟨lo,bit,hk,req,sink⟩ := inv
    simp [a, prepareTrial, Counting, Searching, lo, bit, hk, req, sink]
  have scanned : Counting start p t.env t.sink
      (foldUntil (increment (p.1 ||| p.2)) 0 xs) ∧ t.cursors = f.cursors ∧ t.stopped = false :=
    scannedUntil (count_step xs start p) 0 a 0 live init
  obtain ⟨⟨cnt,q,lo,bit,hk,req,sink⟩,cur,active⟩ := scanned
  have fits : above xs (p.1 ||| p.2) < 2^32 := Nat.lt_of_le_of_lt List.countP_le_length small
  have enough : start.env "k" ≤ t.env "count" ↔
      (start.env "k").toNat ≤ above xs (p.1 ||| p.2) := by
    rw [cnt, tally]
    simp [BitVec.le_def, Nat.mod_eq_of_lt fits]
  rw [trial]
  let z := exec [xs] shift (exec [xs] promote t)
  change Searching start z.env z.sink (probe xs (start.env "k").toNat p) ∧
    z.cursors = f.cursors ∧ z.stopped = false
  by_cases h : (start.env "k").toNat ≤ above xs (p.1 ||| p.2) <;>
    simp [z, promote, shift, Searching, probe, flag, ge_iff_le, enough, h,
      q, lo, bit, hk, req, sink, cur, active]

private theorem trials (xs : List Word) (k n : Nat) (p : Word × Word) :
    repeatUntil (fun a => (probe xs k a, false)) n p = search xs k n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (probe xs k p)

/-- The plugin's complete threshold loop agrees with all 32 model probes.
Only the tally needs a length hypothesis to compare it as a natural. -/
theorem search_exec (xs : List Word) (f : Frame) (live : f.stopped = false)
    (small : xs.length < 2^32) (zero : f.env "floor" = 0) (bit : f.env "bit" = 0x80000000) :
    let t := exec [xs] findCut f
    t.env "floor" = cutoff xs (f.env "k").toNat ∧ t.env "k" = f.env "k" ∧
      t.env "requested" = f.env "requested" ∧ t.sink = f.sink ∧ t.stopped = false := by
  have init : Searching f f.env f.sink (0,0x80000000) := ⟨zero,bit,rfl,rfl,rfl⟩
  obtain ⟨⟨floor,_,hk,req,sink⟩,_,active⟩ := times (search_step xs f small) 32 f live init
  rw [trials] at floor
  exact ⟨floor,hk,req,sink,active⟩

end Lorenz.Library.TopK
