import Lorenz.Plugin.Ranges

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

/-- Bound the advance when at most `n` visits can follow this one. A
merge with an empty reader never compares heads. If we reach the
last budgeted visit, at most one unread word remains. A break on an
earlier visit may still pay for a comparison. -/
private def lead (t : Traversal) (len : Nat → Nat) (n : Nat) : Nat :=
  match t with
  | .merge a b .. =>
    if len a = 0 then 17
    else if len b = 0 ∨ n = 0 then 21
    else t.maxAdvance.ops
  | _ => t.maxAdvance.ops

private theorem lead_succ (t : Traversal) (len : Nat → Nat) (n : Nat) :
    lead t len (n+1) = lead t len 1 := by
  cases t <;> simp [lead]

/-- The first test is already paid. If the body cannot fall through, only
its first visit is reachable. Otherwise, charge the final visit including
any possible break, and only fallthrough paths for the preceding visits.
The closed form avoids iterating over the count. -/
private def visits (p : Paths) (t : Traversal) (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    match p.fall with
    | none => lead t len n + p.peak
    | some k => lead t len 0 + p.bill t.back + n * (lead t len 1 + k + t.back)

private theorem visits_succ (p : Paths) (t : Traversal) (len : Nat → Nat) (n : Nat) :
    p.visits t len (n+1) = lead t len n + p.bill (t.back + p.visits t len n) := by
  cases n with
  | zero => cases h : p.fall <;> simp [visits, bill, h]
  | succ n =>
    rw [lead_succ]
    cases h : p.fall <;> simp [visits, bill, h, Nat.succ_mul, lead_succ] <;> omega

/-- Compute both the path summary and the outgoing local bounds in one
pass. Storing the inferred range at an assignment avoids reanalyzing its
operands each time a later expression reads the same local. -/
private def price (len : Nat → Nat) (ρ : Domain) : Code → Paths × Domain
  | .stop => (⟨1, none⟩, ρ)
  | .set i e => (plain e.cost.unary.ops, ρ.put i (.upper (Countdown.upper ρ e)))
  | .seq a b =>
    let first := price len ρ a
    let last := price len first.2 b
    (first.1.seq last.1, last.2)
  | p@(.branch e a b) =>
    (branch (e.cost.ops + 1) (price len ρ a).1 (price len ρ b).1, Ranges.stable ρ p)
  | p@(.probe _ i e a b) =>
    let hit := (plain 5).seq (price len (ρ.put i .any) a).1
    (branch ((probeTest e.cost).ops + 1) hit (price len ρ b).1, Ranges.stable ρ p)
  | p@(.loop t b) =>
    let inv := Ranges.stable ρ p
    let body := (price len inv b).1
    (plain (t.setup.ops + body.visits t len (t.boundedTrips len ρ)), inv)
  | p => (plain (p.cost 0).ops, Ranges.stable ρ p)

/-- Only executions that fall through need to justify the facts at
the entry to a subsequent statement. -/
private theorem after_ok (len : Nat → Nat) {rs : Stream.Readers} {p : Code} {s t : State} {ρ : Domain}
    (given : ρ.Models s.env) (run : p.eval rs s = some t) (live : t.stopped = false) :
    (price len ρ p).2.Models t.env := by
  induction p generalizing s t ρ with
  | set i e =>
    obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp run
    rw [price,State.write_env]
    exact given.put i (Range.upper_ok (Countdown.upper_ok given ok))
  | seq a b ha hb =>
    obtain ⟨u,left,right⟩ := Option.bind_eq_some_iff.mp run
    split at right
    · rename_i halt
      cases right
      rw [halt] at live
      contradiction
    · rename_i next
      exact hb (ha given left (Bool.eq_false_iff.mpr next)) right live
  | stop => cases run; exact given
  | _ => exact Ranges.stable_eval given run

/-- A trap or an already stopped state cannot run the suffix. -/
private def suffix : Option State → Nat → Nat
  | none, _ => 0
  | some t, k => if t.stopped then 0 else k

private theorem suffix_le (s : Option State) (k : Nat) : suffix s k ≤ k := by
  cases s with
  | none => exact Nat.zero_le _
  | some _ => simp only [suffix]; split <;> omega

/-- Each merge suffix fits its reader's bound. Together they fit the
remaining visit budget, even for an overestimated intermediate length. -/
private def Within (t : Traversal) (len : Nat → Nat) (visits : Nat) (rest : Tails) : Prop :=
  match t with
  | .merge a b .. => rest.1.length ≤ len a ∧ rest.2.length ≤ len b ∧
      rest.1.length + rest.2.length ≤ visits
  | _ => True

private theorem within_inputs (ρ : Domain) (t : Traversal) (rs : Stream.Readers) (len : Nat → Nat)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) :
    Within t len (t.boundedTrips len ρ) (t.inputs rs) := by
  cases t with
  | merge a b _ _ _ _ => exact ⟨le a, le b, Nat.add_le_add (le a) (le b)⟩
  | _ => trivial

private theorem Within.next {t : Traversal} {len : Nat → Nat} {n : Nat} {rest tail : Tails}
    {s u : State} {remaining : Nat} (fit : Within t len (n+1) rest)
    (step : t.advance rest s remaining = some (tail,u)) :
    Within t len n tail := by
  cases t with
  | merge a b x y e i =>
    obtain ⟨l,r⟩ := rest
    cases l <;> cases r <;> simp only [Within, List.length_nil, List.length_cons] at fit
    case cons.cons =>
      simp only [Traversal.advance, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at step
      obtain ⟨v,_,h⟩ := step
      split at h <;> cases h <;> simp only [Within, List.tail_cons, List.length_cons] <;> omega
    all_goals cases step <;> simp [Within] <;> omega
  | _ => trivial

private theorem lead_le {t : Traversal} {len : Nat → Nat} {n : Nat} {rest : Tails}
    (fit : Within t len (n+1) rest) (s : State) :
    (t.advanceFee rest s).ops ≤ lead t len n := by
  have h := (t.advanceFee_le rest s).1
  cases t with
  | merge a b x y e i =>
    rw [lead]
    simp only [Within] at fit
    split
    · have nil : rest.1 = [] := List.length_eq_zero_iff.mp (by omega)
      simp [Traversal.advanceFee, nil]
    split
    · have one : rest.1 = [] ∨ rest.2 = [] := by
        simp only [← List.length_eq_zero_iff]
        omega
      rcases one with hl | hr
      · simp [Traversal.advanceFee, hl]
      · simp [Traversal.advanceFee, hr]
        split <;> decide
    · exact h
  | _ => exact h

private theorem visits_le (rs : Stream.Readers) (t : Traversal) (b : Code) (p : Paths)
    (ρ : Domain) (h : ∀ s k, (Ranges.stable ρ (.loop t b)).Models s.env →
      (b.meter rs s).2.ops + suffix (b.meter rs s).1 k ≤ p.bill k)
    (len : Nat → Nat) (fuel : Nat) (rest : Tails) (s : State) (c : Cost) (n : Nat)
    (le : fuel ≤ n) (fit : Within t len n rest) (given : (Ranges.stable ρ (.loop t b)).Models s.env) :
    (meterVisits t (b.meter rs) fuel rest s c).2.ops ≤ c.ops + p.visits t len n := by
  induction fuel generalizing rest s c n with
  | zero => simp [meterVisits]
  | succ fuel ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [visits_succ, meterVisits]
      have price := lead_le fit s
      split
      · simp only [appendCost]; omega
      · rename_i tail u take
        have next := Ranges.advanced given take
        have step := h u (t.back + p.visits t len n) next
        cases state : (b.meter rs u).1 with
        | none =>
          simp only [state, suffix, appendCost] at step ⊢
          omega
        | some v =>
          cases stopped : v.stopped with
          | true =>
            simp [state, suffix, stopped, appendCost] at step ⊢
            omega
          | false =>
            simp [state, suffix, stopped] at step ⊢
            rw [Code.meter_eval] at state
            apply Nat.le_trans (ih tail v _ n (Nat.le_of_succ_le_succ le) (fit.next take)
              (Ranges.survives next state))
            simp only [appendCost]
            omega

private theorem price_le (rs : Stream.Readers) (p : Code) (s : State) (len : Nat → Nat) (k : Nat)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) {ρ : Domain} (given : ρ.Models s.env) :
    (p.meter rs s).2.ops + suffix (p.meter rs s).1 k ≤ (price len ρ p).1.bill k := by
  induction p generalizing s k ρ with
  | skip | set | emit | finish | update =>
    simp [price, plain_bill]
    exact Nat.add_le_add (Code.spent_le rs _ s (Nat.le_refl _)).1 (suffix_le _ _)
  | stop => simp [Code.meter, Code.meterWith, suffix, price, bill]
  | seq a b ha hb =>
    simp only [price, seq_bill]
    have first := ha s ((price len (price len ρ a).2 b).1.bill k) given
    rw [Code.meter, Code.meterWith, ← Code.meter]
    cases state : (a.meter rs s).1 with
    | none => simpa [state, suffix] using first
    | some t =>
      cases stopped : t.stopped with
      | true => simpa [state, suffix, stopped] using first
      | false =>
        have next := after_ok len given ((Code.meter_eval rs a s).symm.trans state) stopped
        have second := hb t k next
        simp [state, suffix, stopped, appendCost] at first second ⊢
        omega
  | branch e a b ha hb =>
    simp only [price, branch_bill]
    have test := (e.spent_le s.env).1
    rw [Code.meter, Code.meterWith, ← Code.meter]
    split
    · simp only [suffix]; omega
    · have left := ha s k given
      have right := hb s k given
      split <;> simp only [Cost.enter] <;> omega
  | probe reader i e a b ha hb =>
    simp only [price, branch_bill, seq_bill, plain_bill]
    have test := (e.spent_le s.env).1
    rw [Code.meter, Code.meterWith, ← Code.meter]
    simp only [probeTest]
    split
    · simp only [suffix]; omega
    · split
      · rename_i v _
        have hit := ha (s.write i v) k (ρ := ρ.put i .any)
          (by rw [State.write_env]; exact given.put i (Range.any_ok v))
        simp only [Cost.enter, probeHit, appendCost]
        omega
      · have miss := hb s k given
        simp only [Cost.enter]
        omega
  | loop t b hb =>
    simp only [price, plain_bill]
    rw [Code.meter, Code.meterWith, ← Code.meter]
    have visits := visits_le rs t b _ ρ (fun s k h => hb s k h) len
      (t.fuel rs s) (t.inputs rs) s t.setup (t.boundedTrips len ρ)
      (t.fuel_bounded le given) (within_inputs ρ t rs len le) (Ranges.stable_models given _)
    exact Nat.add_le_add visits (suffix_le _ _)

end Paths

/-- Refine the instruction count using upper bounds for each reader.
Keep the existing stack and label bounds. -/
def Code.withRanges (p : Code) (len : Nat → Nat) (ρ : Domain) (c : Cost) : Cost :=
  { c with ops := min c.ops ((Paths.price len ρ p).1.bill 0) }

theorem Code.withRanges_le (p : Code) (len : Nat → Nat) (ρ : Domain) (c : Cost) :
    (p.withRanges len ρ c).Le c :=
  ⟨Nat.min_le_left .., Nat.le_refl _, Nat.le_refl _⟩

theorem Code.spent_le_withRanges (rs : Stream.Readers) (p : Code) (s : State)
    {len : Nat → Nat} {ρ : Domain} {c : Cost} (basic : (p.spent rs s).Le c)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) (given : ρ.Models s.env) :
    (p.spent rs s).Le (p.withRanges len ρ c) := by
  have path := Paths.price_le rs p s len 0 le given
  exact ⟨Nat.le_min.mpr ⟨basic.1, Nat.le_trans (Nat.le_add_right ..) path⟩, basic.2⟩

def Code.withPaths (p : Code) (len : Nat → Nat) (c : Cost) : Cost :=
  p.withRanges len .full c

theorem Code.withPaths_le (p : Code) (len : Nat → Nat) (c : Cost) :
    (p.withPaths len c).Le c :=
  ⟨Nat.min_le_left .., Nat.le_refl _, Nat.le_refl _⟩

theorem Code.spent_le_withPaths (rs : Stream.Readers) (p : Code) (s : State)
    {len : Nat → Nat} {c : Cost} (basic : (p.spent rs s).Le c)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) :
    (p.spent rs s).Le (p.withPaths len c) :=
  p.spent_le_withRanges rs s basic le (Domain.full_models _)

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
