import Lorenz.Stream.Model

/-!
# Output capacity across stream visits

A visit can spend space saved on an earlier one. For example, a decoder that
emits up to eight words for each pair can reserve four slots per visit. It
holds four slots after the first word and spends them on the second.

`Covers` composes these accounts with the existing `Demand` operations. It
bounds both the highest slot ever used and the output still live at exit.
`Cert.pre` checks a finite table of saved slots for one control variable.
Counted loops pay for their whole bound from the surrounding account.
No check or proof needs to expand a literal count.
-/

namespace Lorenz.Stream.Width
open Scalar

/-- Saved slots at a program point. A missing entry excludes that frame. -/
abbrev Pot := Frame → Option Nat

/-- Potential is capacity already paid for by earlier visits.
The first inequality protects every physical write, including erased ones.
The second records the live output plus any capacity set aside for later. -/
def Covers (p : Prog Op Frame Frame) (A B : Pot) (d : Demand) : Prop :=
  ∀ f k i, A f = some i →
    let t := (p.run sem f k).1
    ∃ j, B t = some j ∧
      t.sink.high ≤ max f.sink.high (f.sink.size + i + d.peak) ∧
      (t.sink.size : Int) + j ≤ (f.sink.size : Int) + i + d.net

namespace Covers
variable {p q : Prog Op Frame Frame} {A B C : Pot} {x y : Demand}

/-- The outgoing potential of the first program funds the second. -/
theorem seq (a : Covers p A B x) (b : Covers q B C y) :
    Covers (.seq p q) A C (x.seq y) := by
  intro f k i hi
  obtain ⟨j, hj, peak, net⟩ := a f k i hi
  obtain ⟨z, hz, peak', net'⟩ := b _ ((p.run sem f k).2.cells.remaining k) j hj
  simp only [Prog.run, Prog.thenRun]
  refine ⟨z, hz, ?_⟩
  simp only [Demand.seq]
  omega

/-- Iteration uses the same potential at every visit boundary. -/
theorem loop (a : Covers p A A x) (n : Nat) :
    Covers (.loop n p) A A (x.times n) := by
  induction n with
  | zero =>
    intro f k i hi
    refine ⟨i, hi, Nat.le_max_left .., ?_⟩
    change _ ≤ _ + (0 : Int)
    simp [Prog.run, Prog.iter]
  | succ n ih => exact a.seq ih

/-- A skipped visit consumes no space, so it preserves an invariant with
a nonnegative allowance. A negative net would promise a release on skip. -/
theorem guarded (h : Covers p A A x) (exits : Bool) (nonneg : 0 ≤ x.net) :
    Covers (guardRunning exits p) A A x := by
  intro f k i hi
  rw [guardRunning_run]
  split
  · exact ⟨i, hi, Nat.le_max_left .., by dsimp; omega⟩
  · exact h f k i hi

end Covers

/-- Spend at most `n` new slots, without relying on a release. -/
def pay (n : Nat) := Demand.ofGate n 0

theorem pay_add (a b : Nat) : (pay a).seq (pay b) = pay (a + b) := by
  simp [pay, Demand.ofGate_seq]

theorem pay_loop (a n : Nat) : (pay a).times n = pay (a * n) := by
  induction n with
  | zero => simp [Demand.times, pay, Demand.ofGate, Demand.zero]
  | succ _ h => rw [Demand.times, h, pay_add, Nat.mul_succ, Nat.add_comm]

/-- Entry `u` gives the potential for control word `u`. Missing entries and
indices outside the table cannot justify a visit. -/
abbrev Table := List (Option Nat)
def get (v : Table) (u : Word) := v[u.toNat]?.join
def atKey (key : String) (v : Table) (f : Frame) := get v (f.env key)

private def buildTable (m : Nat) (f : Word → Option Nat) : Table :=
  (List.range m).map fun i => f (BitVec.ofNat 32 i)

private theorem get_buildTable {m i : Nat} {f : Word → Option Nat} {u : Word}
    (h : get (buildTable m f) u = some i) : f u = some i := by
  simp only [get, buildTable, Option.join_eq_some_iff, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, eq⟩ := h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  simpa using eq

/-- Every admitted control state has enough saved slots plus the new
allowance to meet the requirement in the second table. -/
def covered (before after : Table) (extra : Nat) : Bool :=
  (List.range before.length).all fun i =>
    match before[i]?.join with
    | none => true
    | some a => match after[i]?.join with
      | none => false
      | some b => decide (b ≤ a + extra)

theorem covered_sound {before after : Table} {extra i : Nat} {u : Word}
    (ok : covered before after extra = true) (h : get before u = some i) :
    ∃ j, get after u = some j ∧ j ≤ i + extra := by
  have lt := (List.getElem?_eq_some_iff.mp (Option.join_eq_some_iff.mp h)).choose
  have a := List.all_eq_true.mp ok u.toNat (List.mem_range.mpr lt)
  unfold get at *
  simp only [h] at a
  split at a
  · contradiction
  · rename_i eq
    exact ⟨_, eq, of_decide_eq_true a⟩

/-- Recognize a guard or assignment that reads one word. -/
def projection : Expr → Option (String × (Word → Word))
  | .var k => some (k, id)
  | .unary op (.var k) => some (k, op.eval)
  | .bin op (.var k) (.lit c) => some (k, fun x => op.eval x c)
  | .bin op (.lit c) (.var k) => some (k, op.eval c)
  | _ => none

private theorem projection_ok {e : Expr} {k : String} {g : Word → Word}
    (h : projection e = some (k,g)) (f : Frame) : e.eval f.env = g (f.env k) := by
  unfold projection at h
  split at h <;> cases h <;> rfl

/-- Evaluate only expressions whose value follows from the tracked word. -/
private def known (key : String) (u : Word) (e : Expr) : Option Word :=
  if let .lit c := e then some c else do
    let (k, g) ← projection e
    if k = key then some (g u) else none

private theorem known_ok {key : String} {e : Expr} {f : Frame} {v : Word}
    (h : known key (f.env key) e = some v) : e.eval f.env = v := by
  unfold known at h
  split at h
  · cases h; rfl
  obtain ⟨⟨k,g⟩, proj, eq⟩ := Option.bind_eq_some_iff.mp h
  change (if k = key then some (g (f.env key)) else none) = some v at eq
  split at eq
  · rename_i same
    subst k
    cases eq
    exact projection_ok proj f
  contradiction

private def both (a b : Option Nat) : Option Nat := do
  return max (← a) (← b)

private theorem both_le {a b : Option Nat} {i : Nat} (h : both a b = some i) :
    (∃ j, a = some j ∧ j ≤ i) ∧ (∃ j, b = some j ∧ j ≤ i) := by
  simp only [both, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨⟨x, hx, Nat.le_max_left ..⟩, ⟨y, hy, Nat.le_max_right ..⟩⟩

/-- A known guard chooses a single arm. Unknown conditions and the running
flag require both arms. A probe may change the tracked word. -/
private def forTest (key : String) (u : Word) (yes no : Option Nat) : Test → Option Nat
  | .cond e =>
    match known key u e with
    | some x => if x != 0 then yes else no
    | none => both yes no
  | .running => both yes no
  | .probe .. => none

private theorem forTest_sound {key : String} {f : Frame} {g : Test} {a b : Option Nat}
    {i : Nat} (rs : Readers) (h : forTest key (f.env key) a b g = some i) :
    (g.choose rs f = .inl f ∧ ∃ j, a = some j ∧ j ≤ i) ∨
    (g.choose rs f = .inr f ∧ ∃ j, b = some j ∧ j ≤ i) := by
  cases g with
  | probe => contradiction
  | running =>
    simp only [Test.choose]
    split
    · exact .inl ⟨rfl, (both_le h).1⟩
    · exact .inr ⟨rfl, (both_le h).2⟩
  | cond e =>
    simp only [Test.choose]
    simp only [forTest] at h
    cases hk : known key (f.env key) e with
    | some x =>
      rw [known_ok hk]
      rw [hk] at h
      change (if x != 0 then a else b) = some i at h
      split
      · rename_i test
        rw [ite_eq_left test] at h
        exact .inl ⟨rfl, i, h, Nat.le_refl _⟩
      · rename_i test
        rw [ite_eq_right test] at h
        exact .inr ⟨rfl, i, h, Nat.le_refl _⟩
    | none =>
      rw [hk] at h
      split
      · exact .inl ⟨rfl, (both_le h).1⟩
      · exact .inr ⟨rfl, (both_le h).2⟩

/-- Maximum number of reader scans on a path. Counted loops draw no
allowance from reader lengths. Their bodies are checked separately. -/
def scans : Block → Nat
  | .scan (.times _) _ => 0
  | .scan (.each ..) _ | .scan (.zip ..) _ | .scan (.merge ..) _ | .scan (.rows ..) _ => 1
  | .seq a b => scans a + scans b
  | .branch _ a b => max (scans a) (scans b)
  | _ => 0

namespace Cert
variable (c : Cert)

/-- Loop invariant, represented as a table of required slots. -/
def saved : Table := c.phi.map some

/-- At function exit no capacity must be saved for a continuation. -/
def stop : Table := c.phi.map (fun _ => some 0 : Nat → Option Nat)

private def branch (g : Test) (yes no : Table) : Table :=
  buildTable c.phi.length fun u => forTest c.key u (get yes u) (get no u) g

/-- Add a fixed cost to each available entry before entering a block. -/
private def reserve (t : Table) (n : Nat) : Table :=
  buildTable c.phi.length fun u => (get t u).map (· + n)

/-- Backward computation of capacity required to reach postcondition `t`.
An emit needs one slot. A checkpoint keeps the same requirement, taking no
credit for a possible rollback. An update needs no new slot but invalidates
a table tracking either word it can bind. If a block can break, its
continuation may be skipped, so the current state must also meet the
postcondition directly.

At a scan, each saved potential plus the rate must fund one visit ending
with the invariant restored. The invariant must also cover the tail after
the scan, even for empty input or an early exit.

For a counted loop the postcondition itself serves as the invariant.
Check one visit, then reserve the full number of visits at once. We use
the structural width of a visit as a candidate and check it against the
table, since the body can also change the tracked word. -/
def pre : Block → Table → Table
  | .skip, t => t
  | .step (.assign k e), t =>
    if k = c.key then buildTable c.phi.length fun u => (known c.key u e).bind (get t)
    else t
  | .step (.countDown k), t => if k = c.key then [] else t
  | .step (.update _ old _ hit), t => if c.key = old ∨ c.key = hit then [] else t
  | .step (.emit _), t => c.reserve t 1
  | .step (.finish _), t | .step .stop, t => t
  | .seq a b, t =>
    let next := pre b t
    pre a (if a.exits then c.branch .running next t else next)
  | .branch g a b, t => c.branch g (pre a t) (pre b t)
  | .scan (.times n) b, t =>
    if n = 0 then t else
    let fee := b.priceAt false (Scan.allowance fun _ => 0)
    if scans b == 0 && covered t (pre b t) fee then c.reserve t (fee * n) else []
  | .scan (.each 0 x) b, t =>
    if x != c.key && scans b == 0 &&
        covered c.saved (pre b c.saved) c.rate && covered c.saved t 0 then c.saved
    else []
  | _, _ => []

abbrev keyAt := atKey c.key

private theorem unavailable (p : Prog Op Frame Frame) (t : Table) (d : Demand) :
    Covers p (c.keyAt []) (c.keyAt t) d := by
  intro f k i h
  simp [keyAt, atKey, get] at h

private theorem step_sound (rs : Readers) (a : Act) (t : Table) :
    Covers ((Block.step a).code rs) (c.keyAt (c.pre (.step a) t)) (c.keyAt t) (pay 0) := by
  cases a with
  | assign name e =>
    intro f k i h
    simp only [keyAt, atKey, pre] at h
    simp only [Block.code, Prog.run, sem, Act.apply, keyAt, atKey, Frame.env_write]
    have next : get t (if c.key = name then e.eval f.env else f.env c.key) = some i := by
      split at h
      · subst name
        obtain ⟨v, known, available⟩ := Option.bind_eq_some_iff.mp (get_buildTable h)
        simpa [known_ok known] using available
      · rename_i ne
        rw [ite_eq_right (Ne.symm ne)]
        exact h
    exact ⟨i, next, Nat.le_max_left .., by simp [Frame.write, pay, Demand.ofGate]⟩
  | countDown key =>
    simp only [pre]
    split
    · exact c.unavailable _ _ _
    · rename_i ne
      intro f k i h
      refine ⟨i, ?_, ?_⟩
      · simp only [Block.code, Prog.run, sem, Act.apply]
        split
        · exact h
        · simpa only [keyAt, atKey, Frame.env_write, ite_eq_right (Ne.symm ne)] using h
      · simp only [Block.code, Prog.run, sem, Act.apply]
        split <;> simp [Frame.write, pay, Demand.ofGate, Nat.le_max_left]
  | update index old value hit =>
    simp only [pre]
    split
    · exact c.unavailable _ _ _
    · rename_i ne
      have ⟨before,flag⟩ := not_or.mp ne
      intro f k i h
      refine ⟨i, ?_, ?_⟩
      · simp only [Block.code, Prog.run, sem, Act.apply, keyAt, atKey]
        split <;> rw [Frame.env_write, ite_eq_right flag]
        · exact h
        · rename_i w _
          change get t ((f.write old w).env c.key) = some i
          rw [Frame.env_write, ite_eq_right before]
          exact h
      · simp only [Block.code, Prog.run, sem, Act.apply]
        split <;> simp [Frame.write, pay, Demand.ofGate, Nat.le_max_left]
  | emit e =>
    intro f k i h
    simp only [pre, reserve, keyAt, atKey] at h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp (get_buildTable h)
    refine ⟨j, hj, ?_⟩
    simp only [Block.code, Prog.run, sem, Act.apply, Sink.push, pay, Demand.ofGate]
    omega
  | finish e =>
    intro f k i h
    refine ⟨i, h, ?_⟩
    simp only [Block.code, Prog.run, sem, Act.apply, Sink.finish_high, Sink.finish_size,
      pay, Demand.ofGate]
    have := f.sink.marked
    split <;> omega
  | stop =>
    intro f k i h
    refine ⟨i, h, Nat.le_max_left .., ?_⟩
    simp [Block.code, Prog.run, sem, Act.apply, pay, Demand.ofGate]
  | _ => exact c.unavailable _ _ _

private theorem branch_sound {rs : Readers} {g : Test}
    {p q : Prog Op Frame Frame} {a b t : Table} {x y width : Nat}
    (yes : Covers p (c.keyAt a) (c.keyAt t) (pay x))
    (no : Covers q (c.keyAt b) (c.keyAt t) (pay y)) (hx : x ≤ width) (hy : y ≤ width) :
    Covers (.seq (.prim (.test rs g)) (.branch p q))
      (c.keyAt (c.branch g a b)) (c.keyAt t) (pay width) := by
  intro f k i h
  simp only [keyAt, atKey, branch] at h
  simp only [Prog.run, Prog.thenRun, sem]
  rcases forTest_sound (f := f) (g := g) rs (get_buildTable h) with
    ⟨test, j, hj, le⟩ | ⟨test, j, hj, le⟩
  · obtain ⟨w, hw, bound⟩ := yes f ((Usage.tick g.cost).cells.remaining k) j hj
    rw [test]
    refine ⟨w, hw, ?_⟩
    simp only [Sum.elim_inl, pay, Demand.ofGate] at bound ⊢
    omega
  · obtain ⟨w, hw, bound⟩ := no f ((Usage.tick g.cost).cells.remaining k) j hj
    rw [test]
    refine ⟨w, hw, ?_⟩
    simp only [Sum.elim_inr, pay, Demand.ofGate] at bound ⊢
    omega

private theorem continuation_sound {p : Prog Op Frame Frame} {v t : Table} {n : Nat}
    (h : Covers p (c.keyAt v) (c.keyAt t) (pay n)) (exits : Bool) :
    Covers (guardRunning exits p)
      (c.keyAt (if exits then c.branch .running v t else v)) (c.keyAt t) (pay n) := by
  cases exits with
  | false => exact h
  | true =>
    have skip : Covers .skip (c.keyAt t) (c.keyAt t) (pay 0) := by
      intro f k i hi
      exact ⟨i, hi, Nat.le_max_left .., by simp [Prog.run, pay, Demand.ofGate]⟩
    exact c.branch_sound (rs := []) (g := .running) h skip (Nat.le_refl _) (Nat.zero_le _)

/-- Change potentials across an action that preserves both the sink and
the control word, such as advancing the cursor of a scan. -/
private theorem move (a : Act) (v w : Table) (n : Nat)
    (same : ∀ f, (a.apply f).sink = f.sink ∧ (a.apply f).env c.key = f.env c.key)
    (can : ∀ (u : Word) i, get v u = some i → ∃ j, get w u = some j ∧ j ≤ i + n) :
    Covers (.prim (.step a)) (c.keyAt v) (c.keyAt w) (pay n) := by
  intro f k i h
  obtain ⟨j, hj, le⟩ := can _ _ h
  simp only [Prog.run, sem, keyAt, atKey, (same f).1, (same f).2]
  refine ⟨j, hj, Nat.le_max_left .., ?_⟩
  simp only [pay, Demand.ofGate]
  omega

private theorem keeps_key (x : String) (ne : x ≠ c.key) (f : Frame) :
    ((Scan.each 0 x).advance f).sink = f.sink ∧
      ((Scan.each 0 x).advance f).env c.key = f.env c.key := by
  unfold Scan.advance
  split
  · simp [Frame.env_write, Ne.symm ne]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Number of possible visits to the first reader, including skipped ones. -/
def count (rs : Readers) := (Scan.each 0 "").visits rs

/-- Both kinds of loop restore an invariant after one paid visit.
A break also restores it, and all later guarded visits can be skipped. -/
private theorem loop_sound {rs : Readers} (s : Scan) {b : Block} {v t : Table} {fee : Nat}
    (same : ∀ f, (s.advance f).sink = f.sink ∧ (s.advance f).env c.key = f.env c.key)
    (step : covered v (c.pre b v) fee = true)
    (tail : ∀ (u : Word) i, get v u = some i → ∃ j, get t u = some j ∧ j ≤ i + 0)
    (ih : Covers (b.code rs) (c.keyAt (c.pre b v)) (c.keyAt v) (pay 0)) :
    Covers ((Block.scan s b).code rs) (c.keyAt v) (c.keyAt t) (pay (fee * s.visits rs)) := by
  have entry := c.move (.enter (s.inputs rs)) v v 0
    (fun _ => ⟨rfl, rfl⟩) (fun _ i h => ⟨i, h, Nat.le_refl _⟩)
  have visit := c.move (.advance s) v (c.pre b v) fee same (fun _ _ => covered_sound step)
  have leave := c.move .leave v t 0 (fun _ => ⟨rfl, rfl⟩) tail
  have body := (visit.seq ih).guarded b.exits (by simp [pay, Demand.ofGate, Demand.seq])
  have full := entry.seq ((body.loop (s.visits rs)).seq leave)
  rw [pay_add, Nat.add_zero, pay_loop, pay_add, Nat.add_zero, pay_add, Nat.zero_add] at full
  exact full

/-- A fixed reservation pays for the block without any further allowance. -/
private theorem prepaid {p : Prog Op Frame Frame} {t : Table} {n : Nat}
    (paid : Covers p (c.keyAt t) (c.keyAt t) (pay n)) :
    Covers p (c.keyAt (c.reserve t n)) (c.keyAt t) (pay 0) := by
  intro f k i h
  change get (buildTable _ _) (f.env c.key) = some i at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp (get_buildTable h)
  obtain ⟨z, hz, peak, net⟩ := paid f k j hj
  refine ⟨z, hz, ?_⟩
  simp only [pay, Demand.ofGate] at peak net ⊢
  omega

private theorem times_sound {rs : Readers} {n : Nat} {b : Block} {t : Table}
    (ih : Covers (b.code rs) (c.keyAt (c.pre b t)) (c.keyAt t)
      (pay (scans b * (c.rate * count rs)))) :
    Covers ((Block.scan (.times n) b).code rs)
      (c.keyAt (c.pre (.scan (.times n) b) t)) (c.keyAt t) (pay 0) := by
  simp only [pre]
  split
  · subst n
    intro f k i hi
    exact ⟨i, hi, Nat.le_max_left .., by
      simp [Block.code, Prog.run, Prog.thenRun, Scan.visits, Prog.iter, sem, Act.apply,
        pay, Demand.ofGate]⟩
  split
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    rw [ok.1, Nat.zero_mul] at ih
    have same (f : Frame) : (Scan.times n).advance f = f := by
      unfold Scan.advance
      split <;> rfl
    exact c.prepaid (c.loop_sound (.times n) (fun f => by rw [same]; exact ⟨rfl,rfl⟩)
      ok.2 (fun _ i h => ⟨i, h, Nat.le_refl _⟩) ih)
  exact c.unavailable _ _ _

private theorem scan_sound {rs : Readers} {x : String} {b : Block} {t : Table}
    (ih : Covers (b.code rs) (c.keyAt (c.pre b c.saved)) (c.keyAt c.saved)
      (pay (scans b * (c.rate * count rs)))) :
    Covers ((Block.scan (.each 0 x) b).code rs)
      (c.keyAt (c.pre (.scan (.each 0 x) b) t)) (c.keyAt t) (pay (c.rate * count rs)) := by
  simp only [pre]
  split
  · rename_i ok
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ok
    obtain ⟨⟨⟨ne, flat⟩, step⟩, tail⟩ := ok
    rw [flat, Nat.zero_mul] at ih
    exact c.loop_sound (.each 0 x) (c.keeps_key x ne) step (fun _ _ => covered_sound tail) ih
  exact c.unavailable _ _ _

/-- The precondition computed for any block suffices for its actual
execution, at any initial frame and budget. -/
theorem sound (b : Block) (rs : Readers) (t : Table) :
    Covers (b.code rs) (c.keyAt (c.pre b t)) (c.keyAt t)
      (pay (scans b * (c.rate * count rs))) := by
  induction b generalizing t with
  | skip =>
    intro f k i h
    exact ⟨i, h, Nat.le_max_left .., by simp [Block.code, Prog.run, pay, Demand.ofGate, scans]⟩
  | call => exact c.unavailable _ _ _
  | step a =>
    simp only [scans, Nat.zero_mul]
    exact c.step_sound _ _ _
  | seq a b ha hb =>
    rw [scans, Nat.add_mul, ← pay_add]
    exact (ha _).seq (c.continuation_sound (hb t) a.exits)
  | branch g a b ha hb =>
    rw [scans]
    exact c.branch_sound (rs := rs) (g := g) (ha t) (hb t)
      (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
  | scan s b hb =>
    cases s with
    | times n =>
      rw [scans, Nat.zero_mul]
      exact c.times_sound (hb _)
    | each i x =>
      rw [scans, Nat.one_mul]
      cases i with
      | zero => exact c.scan_sound (hb _)
      | succ => exact c.unavailable _ _ _
    | _ => exact c.unavailable _ _ _

/-- The initial table entry covers fixed output in addition to the per-visit
allowance. This bounds the actual high-water mark, including erased writes. -/
theorem peak (f : Func) (xs args : List Word) {base : Nat}
    (ok : get (c.pre f.body c.stop) ((f.start [xs] args).env c.key) = some base) :
    (f.pass [xs] args).1.sink.high ≤ base + scans f.body * (c.rate * count [xs]) := by
  obtain ⟨_, _, bound, _⟩ := c.sound f.body [xs] c.stop (f.start [xs] args) 0 base ok
  simpa [Func.pass, Func.start, Frame.start, Sink.empty, pay, Demand.ofGate] using bound


end Cert
end Lorenz.Stream.Width
