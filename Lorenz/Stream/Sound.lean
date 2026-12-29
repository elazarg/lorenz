import Lorenz.Stream.Model

/-! Work and peak scratch bounds hold for every branch and initial frame.
Discarding a segment can free space without lowering the peak. Each loop
multiplies the price of one iteration by a bound on its visit count. -/
namespace Lorenz.Stream
open Scalar

abbrev Code := Prog Op Frame Frame

def Valid (p : Code) (work count : Nat) : Prop := ∀ f s,
  let r := p.run sem f s
  r.2.Le (.tick work) ∧ r.1.sink.high ≤ f.sink.high + count

private theorem step_peak (a : Act) (f : Frame) :
    (a.apply f).sink.high ≤ f.sink.high + a.count := by
  cases a with
  | emit => exact Nat.max_le.mpr ⟨Nat.le_succ _, Nat.succ_le_succ f.sink.bounded⟩
  | advance scan =>
    simp only [Act.apply, Act.count, Nat.add_zero, Scan.advance]
    split
    · cases scan <;> simp [Frame.write]
      split <;> exact Nat.le_refl _
    · exact Nat.le_refl _
  | _ => simp [Act.apply, Act.count, Frame.write]

private theorem test_sink (g : Test) (rs : Readers) (f : Frame) :
    ((g.choose rs f).elim id id).sink = f.sink := by
  cases g <;> simp only [Test.choose] <;> split <;> rfl

namespace Valid

variable {p q : Code} {u v c d : Nat}

theorem step (a : Act) : Valid (.prim (.step a)) a.cost a.count := by
  intro f _
  exact ⟨.refl _, step_peak a f⟩

theorem seq (hp : Valid p u c) (hq : Valid q v d) : Valid (.seq p q) (u+v) (c+d) := by
  intro f s
  simp only [Prog.run, Prog.thenRun]
  have h := hp f s
  have k := hq (p.run sem f s).1 ((p.run sem f s).2.cells.remaining s)
  constructor
  · rw [← Usage.tick_seq]
    exact Usage.seq_mono h.1 k.1
  · rw [← Nat.add_assoc]
    exact Nat.le_trans k.2 (Nat.add_le_add_right h.2 _)

theorem weaken (hp : Valid p u c) (hu : u ≤ v) (hc : c ≤ d) : Valid p v d := by
  intro f s
  have hh := hp f s
  refine ⟨hh.1.trans ?_, Nat.le_trans hh.2 (Nat.add_le_add_left hc _)⟩
  exact ⟨⟨hu, by simp [Usage.tick, Demand.ofGate, hu]⟩, .refl _, .refl _⟩

theorem loop (hp : Valid p u c) (n : Nat) : Valid (.loop n p) (n*u) (n*c) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact fun _ _ => ⟨.refl _, Nat.le_refl _⟩
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ u, Nat.add_comm _ c]
    exact fun f s => (hp.seq ih) f s

theorem branch (rs : Readers) (g : Test) (hp : Valid p u c) (hq : Valid q v d) :
    Valid (.seq (.prim (.test rs g)) (.branch p q)) (g.cost + max u v) (0 + max c d) := by
  intro f s
  have ht := test_sink g rs f
  simp only [Prog.run, Prog.thenRun, sem, Nat.zero_add]
  rw [← Usage.tick_seq]
  cases he : g.choose rs f with
  | inl a =>
    rw [he] at ht
    change a.sink = f.sink at ht
    have k := hp.weaken (Nat.le_max_left u v) (Nat.le_max_left c d) a
      ((Usage.tick g.cost).cells.remaining s)
    rw [← ht]
    exact ⟨Usage.seq_mono (.refl _) k.1, k.2⟩
  | inr b =>
    rw [he] at ht
    change b.sink = f.sink at ht
    have k := hq.weaken (Nat.le_max_right u v) (Nat.le_max_right c d) b
      ((Usage.tick g.cost).cells.remaining s)
    rw [← ht]
    exact ⟨Usage.seq_mono (.refl _) k.1, k.2⟩

theorem guarded (hp : Valid p u c) (exits : Bool) : Valid (guardRunning exits p) u c := by
  intro f s
  rw [guardRunning_run]
  split
  · have skip : Valid .skip 0 0 := fun _ _ => ⟨.refl _, Nat.le_refl _⟩
    exact skip.weaken (Nat.zero_le u) (Nat.zero_le c) f s
  · exact hp f s

end Valid

/-- If no break can escape a block, a running frame remains live.
In particular, a nested scan handles its own break on leaving. -/
theorem Block.running_of_no_exit (b : Block) (rs : Readers) (f : Frame) (k : Nat)
    (running : f.stopped = false) (closed : b.exits = false) :
    ((b.code rs).run sem f k).1.stopped = false := by
  induction b generalizing f k with
  | skip => exact running
  | step a =>
    cases a with
    | stop => contradiction
    | leave => rfl
    | advance scan =>
      change (scan.advance f).stopped = false
      unfold Scan.advance
      split
      · cases scan <;> simp [Frame.write, running]
        split <;> rfl
      · exact running
    | _ => exact running
  | seq a b ha hb =>
    obtain ⟨left, right⟩ := Bool.or_eq_false_iff.mp closed
    rw [code, left]
    exact hb _ _ (ha f k running left) right
  | branch g y n hy hn =>
    obtain ⟨left, right⟩ := Bool.or_eq_false_iff.mp closed
    have active : ((g.choose rs f).elim id id).stopped = false := by
      cases g <;> simp only [Test.choose] <;> split <;> exact running
    simp only [code, Prog.run, Prog.thenRun, sem]
    cases he : g.choose rs f with
    | inl s =>
      rw [he] at active
      exact hy s _ active left
    | inr s =>
      rw [he] at active
      exact hn s _ active right
  | scan => rfl

theorem Block.exits_of_stopped (b : Block) (rs : Readers) (f : Frame) (k : Nat)
    (running : f.stopped = false) (halt : ((b.code rs).run sem f k).1.stopped = true) :
    b.exits = true := by
  cases h : b.exits with
  | true => rfl
  | false => rw [b.running_of_no_exit rs f k running h] at halt; contradiction

theorem Block.valid (b : Block) (rs : Readers) (n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) :
    Valid (b.code rs) ((b.bound true).eval n) ((b.bound false).eval n) := by
  have constant : ∀ k, (Formula.lit k).eval n = k := by simp [Formula.lit, Formula.eval]
  induction b with
  | skip =>
    simp only [bound, constant]
    exact fun _ _ => ⟨.refl _, Nat.le_refl _⟩
  | step a =>
    simp only [bound, constant]
    exact Valid.step a
  | seq a _ ih ik => exact ih.seq (ik.guarded a.exits)
  | branch g _ _ ih ik =>
    simp only [bound, Formula.eval, constant]
    exact Valid.branch rs g ih ik
  | scan s body ih =>
    simp only [bound, Formula.eval, constant]
    have le := s.visits_le rs n h
    have loopOK := (((Valid.step (.advance s)).seq ih).guarded body.exits).loop (s.visits rs)
    have full := loopOK.weaken (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le)
    exact (Valid.step (.enter (s.inputs rs))).seq (full.seq (Valid.step .leave))

theorem Func.work_bounded (f : Func) (readers : Readers) (args : List Word) (n : Nat)
    (h : ∀ xs ∈ readers, xs.length ≤ n) :
    (f.pass readers args).2.Le (.tick (f.cost n)) :=
  (f.body.valid readers n h (f.start readers args) 0).1.trans
    (Usage.tick_mono (by simpa only [Func.cost, Formula.bound_eval] using f.work.valid n))

/-- Structural inference always produces a valid offer. -/
def Width.structural (readers params : List String) (body : Block) : Width readers params body where
  inferred := (body.bound false).bound
  quote := .exact _
  valid := by
    intro rs args n h
    have peak := (body.valid rs n h (Frame.start readers params rs args) 0).2
    simpa only [Frame.start, Sink.empty, Formula.bound_eval, Nat.zero_add] using peak

theorem Func.peak_bounded (f : Func) (readers : Readers) (args : List Word) (n : Nat)
    (h : ∀ xs ∈ readers, xs.length ≤ n) : (f.pass readers args).1.sink.high ≤ f.width n :=
  Nat.le_trans (f.output.valid readers args n h) (f.output.quote.valid n)

theorem Func.bounded (f : Func) (readers : Readers) (args : List Word) (n : Nat)
    (h : ∀ xs ∈ readers, xs.length ≤ n) : (f.run readers args).1.length ≤ f.width n := by
  simp only [run, Frame.output, List.length_reverse, Sink.length_eq]
  exact Nat.le_trans (f.pass readers args).1.sink.bounded (f.peak_bounded readers args n h)

end Lorenz.Stream
