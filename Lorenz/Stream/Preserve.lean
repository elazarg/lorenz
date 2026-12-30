import Lorenz.Stream.Until

/-!
# Stable stream variables

Check every possible binding of a name, including writes made by successful
probes and by scan steps. The check works directly on blocks and does not
assume a preceding scope check.
-/
namespace Lorenz.Stream

private def scanKeeps (key : String) : Scan → Bool
  | .times _ | .rows .. => true
  | .each _ x => decide (key ≠ x)
  | .zip _ _ x y => decide (key ≠ x ∧ key ≠ y)
  | .merge _ _ x y _ item => decide (key ≠ x ∧ key ≠ y ∧ key ≠ item)

private def actionKeeps (key : String) : Act → Bool
  | .assign x _ | .countDown x => decide (key ≠ x)
  | .update _ old _ hit => decide (key ≠ old ∧ key ≠ hit)
  | .advance s => scanKeeps key s
  | .emit _ | .finish _ | .enter _ | .leave | .stop => true

private def testKeeps (key : String) : Test → Bool
  | .probe _ _ x => decide (key ≠ x)
  | .running | .cond _ => true

/-- Exclude all bindings of `key`, even the temporary names in a merge test. -/
def Block.preserves (key : String) : Block → Bool
  | .skip => true
  | .call c => decide (key ≠ c.dest)
  | .step a => actionKeeps key a
  | .seq a b => a.preserves key && b.preserves key
  | .branch g a b => testKeeps key g && (a.preserves key && b.preserves key)
  | .scan s b => scanKeeps key s && b.preserves key

private theorem advance_eq (key : String) (s : Scan) (f : Frame) (h : scanKeeps key s = true) :
    (s.advance f).env key = f.env key := by
  unfold Scan.advance
  split
  · cases s <;> simp_all [scanKeeps, Frame.env_write, Fold.env_mk]
    split <;> simp [Frame.env_write, Fold.env_mk, h.2.2]
  · rfl

private theorem act_eq (key : String) (a : Act) (f : Frame) (h : actionKeeps key a = true) :
    (a.apply f).env key = f.env key := by
  cases a with
  | advance s => exact advance_eq key s f h
  | assign x _ =>
    have ne : key ≠ x := of_decide_eq_true h
    simp [Act.apply, Frame.env_write, ne]
  | countDown x =>
    have ne : key ≠ x := of_decide_eq_true h
    rw [Act.apply]
    split
    · rfl
    · simp [Frame.env_write, ne]
  | update _ old _ hit =>
    have ne : key ≠ old ∧ key ≠ hit := of_decide_eq_true h
    simp only [Act.apply]
    split <;> simp [Frame.env_write, Fold.env_mk, ne.1, ne.2]
  | _ => rfl

private theorem test_eq (key : String) (g : Test) (rs : Readers) (f : Frame)
    (h : testKeeps key g = true) : ((g.choose rs f).elim id id).env key = f.env key := by
  cases g <;> simp only [Test.choose] <;> split <;> try rfl
  simp [testKeeps] at h
  simp [Frame.env_write, h]

private def Stable (key : String) (p : Code) : Prop :=
  ∀ f k, (p.run sem f k).1.env key = f.env key

private theorem Stable.seq {key : String} {p q : Code} (a : Stable key p) (b : Stable key q) :
    Stable key (.seq p q) :=
  fun f k => (b (p.run sem f k).1 ((p.run sem f k).2.cells.remaining k)).trans (a f k)

private theorem Stable.guarded {key : String} {p : Code} (a : Stable key p) (exits : Bool) :
    Stable key (guardRunning exits p) := by
  intro f k
  rw [guardRunning_run]
  split
  · rfl
  · exact a f k

private theorem Stable.loop {key : String} {p : Code} (a : Stable key p) (n : Nat) :
    Stable key (.loop n p) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ _ ih => exact a.seq ih

private theorem stable (key : String) (b : Block) (rs : Readers) (h : b.preserves key = true) :
    Stable key (b.code rs) := by
  induction b with
  | skip => exact fun _ _ => rfl
  | call c =>
    have ne : key ≠ c.dest := of_decide_eq_true h
    exact fun f _ => (Frame.env_write f _ _ _).trans (ite_eq_right ne)
  | step a => exact fun f _ => act_eq key a f h
  | seq a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    exact (ha x).seq ((hb y).guarded a.exits)
  | branch g a b ha hb =>
    obtain ⟨watch,both⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
    intro f k
    have chosen := test_eq key g rs f watch
    simp only [Block.code, Prog.run, Prog.thenRun, sem]
    cases he : g.choose rs f with
    | inl s =>
      rw [he] at chosen
      exact (ha x s ((Usage.tick g.cost).cells.remaining k)).trans chosen
    | inr s =>
      rw [he] at chosen
      exact (hb y s ((Usage.tick g.cost).cells.remaining k)).trans chosen
  | scan s b ih =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    have enter : Stable key (.prim (.step (.enter (s.inputs rs)))) := fun _ _ => rfl
    have leave : Stable key (.prim (.step .leave)) := fun _ _ => rfl
    have advance : Stable key (.prim (.step (.advance s))) := fun f _ => advance_eq key s f x
    have visit := (advance.seq (ih y)).guarded b.exits
    exact enter.seq ((visit.loop (s.visits rs)).seq leave)

/-- A variable that the block cannot bind keeps its initial value on every execution. -/
theorem Block.env_eq (key : String) (b : Block) (rs : Readers) (f : Frame)
    (h : b.preserves key = true) : (Fold.exec rs b f).env key = f.env key :=
  stable key b rs h f 0

end Lorenz.Stream
