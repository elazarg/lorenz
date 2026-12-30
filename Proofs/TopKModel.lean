import Lorenz.ScalarExpr

/-!
# Selecting the largest k readings

Counting every copy at or above a positive threshold characterizes
the selected multiset together with its length. Ordering is a separate
pass. The requested count is clipped to the sample size before selection.
-/
namespace Lorenz.Library.TopK
open Scalar

def above (xs : List Word) (x : Word) := xs.countP (fun y => decide (x ≤ y))

def probe (xs : List Word) (k : Nat) (state : Word × Word) : Word × Word :=
  let test := state.1 ||| state.2
  (if k ≤ above xs test then test else state.1, state.2 >>> 1)

def search (xs : List Word) (k : Nat) : Nat → Word × Word → Word × Word
  | 0, s => s
  | n+1, s => search xs k n (probe xs k s)

def cutoff (xs : List Word) (k : Nat) : Word := (search xs k 32 (0,0x80000000)).1

def better (xs : List Word) (c : Word) := xs.filter (fun x => decide (c < x))

def select (xs : List Word) (k : Nat) : List Word :=
  let c := cutoff xs k
  better xs c ++ List.replicate (k - (better xs c).length) c

/-- The largest smaller reading, or zero when there is none. -/
def lower (xs : List Word) (c : Word) : Word :=
  xs.foldl (fun w x => if x < c then max w x else w) 0

def choose (xs : List Word) (c : Word) (used : Nat) : Word × Nat :=
  if used < xs.count c then (c,used+1) else (lower xs c,1)

def emit (xs : List Word) : Nat → Word → Nat → List Word
  | 0, _, _ => []
  | n+1, c, used =>
    let next := choose xs c used
    next.1 :: emit xs n next.1 next.2

def order (xs : List Word) := emit xs xs.length 0xffffffff 0

def result (xs : List Word) (k : Nat) := order (select xs (min k xs.length))

end Lorenz.Library.TopK
