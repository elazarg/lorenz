import Lorenz.Plugin.Meter

/-!
# Charging a suffix only on paths that reach it

A path can finish at the current instruction or fall through to a suffix.
The suffix may be the rest of a block, or the back edge of a scan. Its
cost is nonnegative, so a terminating path cheaper than the most expensive
fallthrough never affects the maximum. This gives a constant-size summary
and a closed form for any number of visits.
-/
namespace Lorenz.Plugin
open Wasm

private structure Paths where
  peak : Nat
  fall : Option Nat

namespace Paths

/-- Longest path with a suffix of `k` operations. A missing fallthrough
makes the suffix unreachable, even when its price is large. -/
private def bill (p : Paths) (k : Nat) : Nat :=
  match p.fall with
  | none => p.peak
  | some n => max p.peak (n + k)

private def plain (n : Nat) : Paths := ⟨n, some n⟩

private def seq (p q : Paths) : Paths :=
  ⟨p.bill q.peak, p.fall.bind fun a => q.fall.map (a + ·)⟩

private def branch (test : Nat) (p q : Paths) : Paths :=
  ⟨test + max p.peak q.peak, (Option.merge max p.fall q.fall).map (test + ·)⟩

private theorem plain_bill (n k : Nat) : (plain n).bill k = n + k := by
  simp [plain, bill]

private theorem seq_bill (p q : Paths) (k : Nat) :
    (p.seq q).bill k = p.bill (q.bill k) := by
  cases a : p.fall <;> cases b : q.fall <;> simp [seq, bill, a, b] <;> omega

private theorem branch_bill (test : Nat) (p q : Paths) (k : Nat) :
    (branch test p q).bill k = test + max (p.bill k) (q.bill k) := by
  cases a : p.fall <;> cases b : q.fall <;>
    simp [branch, bill, Option.merge, a, b] <;> omega

/-- The first test has already been paid. The last visit may stop after
the load and body. Earlier visits must reach the back edge and next test.
If fallthrough is impossible there can be at most one visit. -/
private def visits (p : Paths) : Nat → Nat
  | 0 => 0
  | n+1 => 5 + p.bill 9 + n * ((p.fall.map (14 + ·)).getD 0)

private theorem visits_succ (p : Paths) (n : Nat) :
    p.visits (n+1) = 5 + p.bill (9 + p.visits n) := by
  cases n with
  | zero => simp [visits]
  | succ n =>
    cases h : p.fall <;> simp [visits, bill, h, Nat.succ_mul] <;> omega

private def price (n : Nat) : Code → Paths
  | .stop => ⟨1, none⟩
  | .seq a b => (price n a).seq (price n b)
  | .branch e a b => branch (e.cost.ops + 1) (price n a) (price n b)
  | .probe _ _ e a b =>
    branch ((probeTest e.cost).ops + 1) ((plain 5).seq (price n a)) (price n b)
  | .scan _ _ b => plain (8 + (price n b).visits n)
  | p => plain (p.cost n).ops

/-- A trap or an already stopped state cannot run the suffix. -/
private def suffix : Option State → Nat → Nat
  | none, _ => 0
  | some t, k => if t.stopped then 0 else k

private theorem suffix_le (s : Option State) (k : Nat) : suffix s k ≤ k := by
  cases s with
  | none => exact Nat.zero_le _
  | some _ => simp only [suffix]; split <;> omega

private theorem visits_le (i : Nat) (body : State → Option State × Cost) (p : Paths)
    (h : ∀ s k, (body s).2.ops + suffix (body s).1 k ≤ p.bill k)
    (ys : List Word) (s : State) (c : Cost) (n : Nat) (le : ys.length ≤ n) :
    (meterVisits i body ys s c).2.ops ≤ c.ops + p.visits n := by
  induction ys generalizing s c n with
  | nil => simp [meterVisits]
  | cons x xs ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      rw [visits_succ]
      have step := h (s.write i x) (9 + p.visits n)
      simp only [meterVisits]
      cases state : (body (s.write i x)).1 with
      | none =>
        simp only [state, suffix, appendCost] at step ⊢
        omega
      | some t =>
        cases stopped : t.stopped with
        | true =>
          simp [state, suffix, stopped, appendCost] at step ⊢
          omega
        | false =>
          simp [state, suffix, stopped] at step ⊢
          apply Nat.le_trans (ih t _ n (by simpa using le))
          simp only [appendCost]
          omega

private theorem price_le (rs : Stream.Readers) (p : Code) (s : State) (n k : Nat)
    (le : span (sizes rs) ≤ n) :
    (p.meter rs s).2.ops + suffix (p.meter rs s).1 k ≤ (price n p).bill k := by
  induction p generalizing s k with
  | skip | set | emit | finish =>
    simp [price, plain_bill]
    exact Nat.add_le_add (Code.spent_le rs _ s le).1 (suffix_le _ _)
  | stop => simp [Code.meter, Code.meterWith, suffix, price, bill]
  | seq a b ha hb =>
    rw [price, seq_bill]
    have first := ha s ((price n b).bill k)
    rw [Code.meter, Code.meterWith, ← Code.meter]
    cases state : (a.meter rs s).1 with
    | none => simpa [state, suffix] using first
    | some t =>
      cases stopped : t.stopped with
      | true => simpa [state, suffix, stopped] using first
      | false =>
        have second := hb t k
        simp [state, suffix, stopped, appendCost] at first second ⊢
        omega
  | branch e a b ha hb =>
    rw [price, branch_bill]
    have test := (e.spent_le s.env).1
    rw [Code.meter, Code.meterWith, ← Code.meter]
    split
    · simp only [suffix]; omega
    · have left := ha s k
      have right := hb s k
      split <;> simp only [Cost.enter] <;> omega
  | probe reader i e a b ha hb =>
    rw [price, branch_bill, seq_bill, plain_bill]
    have test := (e.spent_le s.env).1
    rw [Code.meter, Code.meterWith, ← Code.meter]
    simp only [probeTest]
    split
    · simp only [suffix]; omega
    · split
      · rename_i v _
        have hit := ha (s.write i v) k
        simp only [Cost.enter, probeHit, appendCost]
        omega
      · have miss := hb s k
        simp only [Cost.enter]
        omega
  | scan reader i b hb =>
    rw [price, plain_bill, Code.meter, Code.meterWith, ← Code.meter]
    have len := Nat.le_trans (Stream.length_readAt rs reader _ (bounded rs)) le
    have visits := visits_le i (b.meter rs) (price n b) hb (Stream.readAt rs reader) s ⟨8,2,2⟩ n len
    exact Nat.add_le_add visits (suffix_le _ _)

end Paths

/-- Retain the existing stack and label bounds. Only the instruction
count changes when an exit can skip work. -/
def Code.ceiling (n : Nat) (p : Code) : Cost :=
  let c := p.cost n
  { c with ops := min c.ops ((Paths.price n p).bill 0) }

theorem Code.ceiling_le (p : Code) (n : Nat) : (p.ceiling n).Le (p.cost n) := by
  exact ⟨Nat.min_le_left .., Nat.le_refl _, Nat.le_refl _⟩

theorem Code.spent_le_ceiling (rs : Stream.Readers) (p : Code) (s : State) {n : Nat}
    (le : span (sizes rs) ≤ n) : (p.spent rs s).Le (p.ceiling n) := by
  have basic := p.spent_le rs s le
  have path := Paths.price_le rs p s n 0 le
  exact ⟨Nat.le_min.mpr ⟨basic.1, Nat.le_trans (Nat.le_add_right ..) path⟩, basic.2⟩

end Lorenz.Plugin
