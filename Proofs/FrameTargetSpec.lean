import Proofs.Frames

/-!
# Natural-number specification of the frame report

Path zero exceeds the wire limit. Path one returns the input after
both reservations fail. Path two succeeds on the retry and path three
succeeds immediately. Only the two successes include a wire.
-/
namespace Lorenz.Library.FrameTarget
open Scalar

structure Report where
  path : Nat
  m : Nat
  draw : Nat
  refund : Nat
  peak : Nat
  deriving Repr, DecidableEq

def plan (n zeros space : Nat) : Report :=
  let m := n + zeros + 2
  let cut := n + 2 + m
  if m > 4096 then ⟨0,m,29 + 17*n + 4*zeros,0,n+3⟩
  else if space < cut then ⟨1,m,34 + 18*n + 5*zeros,m-1,n+3⟩
  else if space = cut then ⟨2,m,45 + 26*n + 7*zeros,0,cut⟩
  else ⟨3,m,34 + 18*n + 5*zeros,0,cut+1⟩

def Report.header (r : Report) : List Word :=
  [r.path,r.m,r.draw,r.draw-r.refund,r.peak].map (BitVec.ofNat 32)

def Report.words (r : Report) (xs : List Word) :=
  r.header ++ if 2 ≤ r.path then Frames.frame xs else []

def request (xs : List Word) (fuel space depth : Nat) : Option (List Word) :=
  let r := plan xs.length (xs.count 0) space
  if 2 ≤ depth ∧ xs.length + 3 ≤ space ∧ r.draw ≤ fuel then some (r.words xs) else none

/-- All fields fit a word and the refund never exceeds the draw. -/
theorem fields (n zeros space : Nat) (small : n ≤ 4096) (valid : zeros ≤ n) :
    let r := plan n zeros space
    r.path ≤ 3 ∧ r.m = n + zeros + 2 ∧ 29 + 17*n ≤ r.draw ∧ r.refund ≤ r.draw ∧
      r.draw < 2^32 ∧ r.peak < 2^32 ∧ (2 ≤ r.path → r.m ≤ 4096) := by
  unfold plan
  dsimp only
  repeat' split
  all_goals simp <;> omega

end Lorenz.Library.FrameTarget
