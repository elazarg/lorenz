import Lorenz.Stream.Model

/-!
# Exact peak for streams without rollback

Without a rollback the peak is the larger of the incoming peak and the
final output size. In-place updates preserve both. A complete pass starts
with an empty sink.
-/
namespace Lorenz.Stream

/-- Syntactically exclude every checkpoint, including those hidden inside
a nested scan or a branch that a particular input might skip. -/
def Block.appends : Block → Bool
  | .step (.finish _) => false
  | .step _ | .skip | .call _ => true
  | .seq a b | .branch _ a b => a.appends && b.appends
  | .scan _ body => body.appends

private def AtPeak (prior : Nat) (f : Frame) : Prop :=
  f.sink.high = max prior f.sink.size

private def Preserves (p : Prog Op Frame Frame) : Prop :=
  ∀ prior f k, AtPeak prior f → AtPeak prior (p.run sem f k).1

private theorem Preserves.seq {p q : Prog Op Frame Frame} (a : Preserves p) (b : Preserves q) :
    Preserves (.seq p q) :=
  fun prior f k h => b prior _ ((p.run sem f k).2.cells.remaining k) (a prior f k h)

private theorem Preserves.guarded {p : Prog Op Frame Frame} (a : Preserves p) (exits : Bool) :
    Preserves (guardRunning exits p) := by
  intro prior f k h
  rw [guardRunning_run]
  split
  · exact h
  · exact a prior f k h

private theorem Preserves.loop {p : Prog Op Frame Frame} (a : Preserves p) (n : Nat) :
    Preserves (.loop n p) := by
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ _ ih => exact a.seq ih

private theorem advance (scan : Scan) : Preserves (.prim (.step (.advance scan))) := by
  intro prior f k h
  have same : (scan.advance f).sink = f.sink := by
    unfold Scan.advance
    split
    · cases scan <;> simp [Frame.write]
      split <;> rfl
    · rfl
  change AtPeak prior (scan.advance f)
  unfold AtPeak
  rw [same]
  exact h

private theorem keeps {b : Block} (ok : b.appends = true) (rs : Readers) :
    Preserves (b.code rs) := by
  induction b with
  | skip | call => exact fun _ _ _ h => h
  | step a =>
    cases a with
    | finish => contradiction
    | advance s => exact advance s
    | countDown key =>
      intro prior f k h
      change AtPeak prior ((Act.countDown key).apply f)
      simp only [Act.apply]
      split <;> exact h
    | update index old value hit =>
      intro prior f k h
      change AtPeak prior ((Act.update index old value hit).apply f)
      simp only [Act.apply]
      split <;> exact h
    | emit e =>
      intro prior f k h
      change max f.sink.high (f.sink.size + 1) = max prior (f.sink.size + 1)
      rw [show f.sink.high = _ from h, Nat.max_assoc, Nat.max_eq_right (Nat.le_succ _)]
    | _ => exact fun _ _ _ h => h
  | seq left _ a b =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact (a x).seq ((b y).guarded left.exits)
  | branch g _ _ a b =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    intro prior f k h
    have chosen : AtPeak prior ((g.choose rs f).elim id id) := by
      cases g <;> simp only [Test.choose] <;> split <;> exact h
    simp only [Block.code, Prog.run, Prog.thenRun, sem]
    cases he : g.choose rs f with
    | inl s =>
      rw [he] at chosen
      exact a x prior s ((Usage.tick g.cost).cells.remaining k) chosen
    | inr s =>
      rw [he] at chosen
      exact b y prior s ((Usage.tick g.cost).cells.remaining k) chosen
  | scan s b body =>
    have entry : Preserves (.prim (.step (.enter (s.inputs rs)))) := fun _ _ _ h => h
    have leave : Preserves (.prim (.step .leave)) := fun _ _ _ h => h
    have visit := ((advance s).seq (body ok)).guarded b.exits
    exact entry.seq ((visit.loop (s.visits rs)).seq leave)

/-- A block without checkpoints may follow a rollback. The earlier peak remains
visible until the new output grows past it. -/
theorem Block.peak_eq (b : Block) (rs : Readers) (f : Frame) (k : Nat)
    (appends : b.appends = true) :
    let s := ((b.code rs).run sem f k).1.sink
    s.high = max f.sink.high s.size :=
  keeps appends rs f.sink.high f k (Nat.max_eq_left f.sink.bounded).symm

/-- For a stream without checkpoints the exact peak is its output length. -/
theorem Func.peak_eq (f : Func) (rs : Readers) (args : List Scalar.Word)
    (appends : f.body.appends = true) :
    (f.pass rs args).1.sink.high = (f.run rs args).1.length := by
  simp only [run, List.length_reverse, Frame.output, Sink.length_eq]
  have peak := f.body.peak_eq rs (f.start rs args) 0 appends
  simpa only [pass, start, Frame.start, Sink.empty, Nat.zero_max] using peak

end Lorenz.Stream
