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

/-- A scan charges its own reader's allowance. Other instruction costs
are independent of the input lengths. -/
private def price (len : Nat → Nat) : Code → Paths
  | .stop => ⟨1, none⟩
  | .seq a b => (price len a).seq (price len b)
  | .branch e a b => branch (e.cost.ops + 1) (price len a) (price len b)
  | .probe _ _ e a b =>
    branch ((probeTest e.cost).ops + 1) ((plain 5).seq (price len a)) (price len b)
  | .scan reader _ b => plain (8 + (price len b).visits (len reader))
  | p => plain (p.cost 0).ops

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

private theorem price_le (rs : Stream.Readers) (p : Code) (s : State) (len : Nat → Nat) (k : Nat)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) :
    (p.meter rs s).2.ops + suffix (p.meter rs s).1 k ≤ (price len p).bill k := by
  induction p generalizing s k with
  | skip | set | emit | finish =>
    simp [price, plain_bill]
    exact Nat.add_le_add (Code.spent_le rs _ s (Nat.le_refl _)).1 (suffix_le _ _)
  | stop => simp [Code.meter, Code.meterWith, suffix, price, bill]
  | seq a b ha hb =>
    rw [price, seq_bill]
    have first := ha s ((price len b).bill k)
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
    have visits := visits_le i (b.meter rs) (price len b) hb (Stream.readAt rs reader) s
      ⟨8,2,2⟩ (len reader) (le reader)
    exact Nat.add_le_add visits (suffix_le _ _)

end Paths

/-- Retain the stack and label bounds while tightening the instruction
count for paths through the supplied reader lengths. -/
private def Code.withPaths (p : Code) (len : Nat → Nat) (c : Cost) : Cost :=
  { c with ops := min c.ops ((Paths.price len p).bill 0) }

private theorem Code.withPaths_le (p : Code) (len : Nat → Nat) (c : Cost) :
    (p.withPaths len c).Le c :=
  ⟨Nat.min_le_left .., Nat.le_refl _, Nat.le_refl _⟩

private theorem Code.spent_le_withPaths (rs : Stream.Readers) (p : Code) (s : State)
    {len : Nat → Nat} {c : Cost} (basic : (p.spent rs s).Le c)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) :
    (p.spent rs s).Le (p.withPaths len c) := by
  have path := Paths.price_le rs p s len 0 le
  exact ⟨Nat.le_min.mpr ⟨basic.1, Nat.le_trans (Nat.le_add_right ..) path⟩, basic.2⟩

/-- The deployment ceiling assumes every reader may reach the limit. -/
def Code.ceiling (n : Nat) (p : Code) : Cost :=
  p.withPaths (fun _ => n) (p.cost n)

theorem Code.ceiling_le (p : Code) (n : Nat) : (p.ceiling n).Le (p.cost n) :=
  p.withPaths_le _ _

theorem Code.spent_le_ceiling (rs : Stream.Readers) (p : Code) (s : State) {n : Nat}
    (le : span (sizes rs) ≤ n) : (p.spent rs s).Le (p.ceiling n) :=
  p.spent_le_withPaths rs s (p.spent_le rs s le) fun i =>
    Nat.le_trans (Stream.length_readAt rs i _ (bounded rs)) le

/-- Tighten the deployment ceiling using each scan's actual reader length.
A missing reader behaves like the empty list in `Stream.readAt`. -/
def Code.ceilingAt (n : Nat) (ns : List Nat) (p : Code) : Cost :=
  p.withPaths (fun i => ns[i]?.getD 0) (p.ceiling n)

theorem Code.ceilingAt_le (p : Code) (n : Nat) (ns : List Nat) :
    (p.ceilingAt n ns).Le (p.ceiling n) :=
  p.withPaths_le _ _

/-- Reader lengths can be supplied as upper bounds when a preceding
pass produces one of the inputs. -/
theorem Code.spent_le_ceilingAt_of_le (rs : Stream.Readers) (p : Code) (s : State)
    {n : Nat} {ns : List Nat} (le : span (sizes rs) ≤ n)
    (bound : ∀ i, (Stream.readAt rs i).length ≤ ns[i]?.getD 0) :
    (p.spent rs s).Le (p.ceilingAt n ns) :=
  p.spent_le_withPaths rs s (p.spent_le_ceiling rs s le) bound

theorem Code.spent_le_ceilingAt (rs : Stream.Readers) (p : Code) (s : State) {n : Nat}
    (le : span (sizes rs) ≤ n) : (p.spent rs s).Le (p.ceilingAt n (sizes rs)) := by
  apply p.spent_le_ceilingAt_of_le rs s le
  intro i
  simp only [Stream.readAt, sizes, List.getElem?_map]
  cases rs[i]? <;> exact Nat.le_refl _

end Lorenz.Plugin
