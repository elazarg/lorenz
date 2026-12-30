import Lorenz.Stream.Append
import Lorenz.Stream.Sound

/-!
# Scratch shared across a rollback

After a speculative pass, a continuation can either append to its output
or discard it and start again. The old high-water mark survives both paths.
A discard reuses space only if the pass left the initial checkpoint intact.
-/
namespace Lorenz.Stream
namespace Checkpoint

/-- Structural width counts from the current size, even if a previous
rollback left a higher peak. A checkpoint-free block also preserves the mark. -/
private def Counts (p : Code) (width : Nat) (keeps : Bool) : Prop :=
  ∀ f k, let s := (p.run sem f k).1.sink
    s.high ≤ max f.sink.high (f.sink.size + width) ∧
    s.size ≤ f.sink.size + width ∧ (keeps = true → s.mark = f.sink.mark)

namespace Counts
variable {p q : Code} {a b : Nat} {x y : Bool}

private theorem seq (h : Counts p a x) (i : Counts q b y) :
    Counts (.seq p q) (a+b) (x && y) := by
  intro f k
  obtain ⟨peak,size,mark⟩ := h f k
  obtain ⟨peak',size',mark'⟩ := i (p.run sem f k).1 ((p.run sem f k).2.cells.remaining k)
  simp only [Prog.run,Prog.thenRun]
  refine ⟨by omega, by omega, ?_⟩
  intro ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  exact (mark' right).trans (mark left)

private theorem guarded (h : Counts p a x) (exits : Bool) :
    Counts (guardRunning exits p) a x := by
  intro f k
  rw [guardRunning_run]
  split
  · exact ⟨Nat.le_max_left .., Nat.le_add_right .., fun _ => rfl⟩
  · exact h f k

private theorem loop (h : Counts p a x) (n : Nat) : Counts (.loop n p) (n*a) x := by
  induction n with
  | zero => exact fun _ _ => ⟨Nat.le_max_left .., Nat.le_add_right .., fun _ => rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*a)]
    have both := h.seq ih
    rw [Bool.and_self] at both
    exact fun f k => both f k

private theorem weaken (h : Counts p a x) (le : a ≤ b) (ok : y = true → x = true) :
    Counts p b y := by
  intro f k
  obtain ⟨peak,size,mark⟩ := h f k
  exact ⟨by omega, by omega, fun eq => mark (ok eq)⟩

private theorem branch (rs : Readers) (g : Test) (h : Counts p a x) (i : Counts q b y) :
    Counts (.seq (.prim (.test rs g)) (.branch p q)) (max a b) (x && y) := by
  intro f k
  have same := g.choose_sink rs f
  simp only [Prog.run,Prog.thenRun,sem]
  cases he : g.choose rs f with
  | inl s =>
    rw [he] at same
    change s.sink = f.sink at same
    rw [← same]
    exact h.weaken (Nat.le_max_left ..) (fun ok => (Bool.and_eq_true_iff.mp ok).1)
      s ((Usage.tick g.cost).cells.remaining k)
  | inr s =>
    rw [he] at same
    change s.sink = f.sink at same
    rw [← same]
    exact i.weaken (Nat.le_max_right ..) (fun ok => (Bool.and_eq_true_iff.mp ok).2)
      s ((Usage.tick g.cost).cells.remaining k)

private theorem step (act : Act) :
    Counts (.prim (.step act)) act.count (Block.step act).appends := by
  intro f k
  simp only [Prog.run,sem]
  cases act with
  | emit => exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ => rfl⟩
  | finish =>
    simp only [Act.apply,Act.count,Sink.finish_high,Sink.finish_size,Nat.add_zero,
      Block.appends,Bool.false_eq_true]
    refine ⟨Nat.le_max_left ..,?_,fun h => False.elim h⟩
    split
    · exact f.sink.marked
    · exact Nat.le_refl _
  | advance scan =>
    have same : (scan.advance f).sink = f.sink := by
      unfold Scan.advance
      split
      · cases scan <;> simp [Frame.write]
        split <;> rfl
      · rfl
    simp only [Act.apply,same]
    exact ⟨Nat.le_max_left .., Nat.le_refl _, fun _ => trivial⟩
  | countDown | update =>
    simp only [Act.apply]
    split <;> exact ⟨Nat.le_max_left .., Nat.le_refl _, fun _ => rfl⟩
  | _ => exact ⟨Nat.le_max_left .., Nat.le_refl _, fun _ => rfl⟩
end Counts

private theorem structural (b : Block) (rs : Readers) (len : Nat → Nat)
    (sizes : ∀ i, (readAt rs i).length ≤ len i) :
    Counts (b.code rs) (b.priceAt false (Scan.allowance len)) b.appends := by
  induction b with
  | skip | call => exact fun _ _ => ⟨Nat.le_max_left ..,Nat.le_refl _,fun _ => rfl⟩
  | step a => exact Counts.step a
  | seq a _ x y => exact x.seq (y.guarded a.exits)
  | branch g _ _ x y =>
    simp only [Block.priceAt,Bool.false_eq_true,ite_false,Nat.zero_add]
    exact Counts.branch rs g x y
  | scan s body ih =>
    have one := ((Counts.step (.advance s)).seq ih).guarded body.exits
    have many := (one.loop (s.visits rs)).weaken
      (Nat.mul_le_mul_right _ (s.visits_allowance rs len sizes)) id
    have all := (Counts.step (.enter (s.inputs rs))).seq (many.seq (Counts.step .leave))
    simpa only [Block.code,Block.priceAt,Block.appends,Act.count,Bool.true_and,Bool.and_true,
      Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero] using all

end Checkpoint

theorem Block.mark_eq (b : Block) (rs : Readers) (f : Frame) (k : Nat)
    (appends : b.appends = true) : ((b.code rs).run sem f k).1.sink.mark = f.sink.mark :=
  (Checkpoint.structural b rs (fun i => (readAt rs i).length)
    (fun _ => Nat.le_refl _) f k).2.2 appends

namespace Checkpoint

/-- Keep two independent allowances so that a tree of branches does not
duplicate the speculative width. The first counts additions to that width.
The second starts at zero after a discard. -/
private structure Extra (b : Block) where
  added : Formula
  fresh : Formula
  valid : ∀ rs n, (∀ xs ∈ rs, xs.length ≤ n) → ∀ f k, f.sink.mark = 0 →
    ((b.code rs).run sem f k).1.sink.high ≤ max (f.sink.high + added.eval n) (fresh.eval n)

private def ordinary (b : Block) : Extra b where
  added := b.bound false
  fresh := .lit 0
  valid rs n size f k _ := Nat.le_trans (b.valid rs n size f k).2 (Nat.le_max_left ..)

private def discard (w : Scalar.Word) (zero : w = 0) (b : Block) :
    Extra (.seq (.step (.finish (.lit w))) b) where
  added := .lit 0
  fresh := b.bound false
  valid := by
    intro rs n size f k mark
    let t := { f with sink := f.sink.finish w }
    have h := structural b rs (fun _ => n) (fun i => length_readAt rs i n size)
      t ((Usage.tick (Act.finish (.lit w)).cost).cells.remaining k)
    have peak := h.1
    rw [← Block.bound_priceAt] at peak
    simp only [t,Sink.finish_high,Sink.finish_size,zero,ite_true,mark,Nat.zero_add] at peak
    simp only [zero,Formula.lit,Formula.eval,Nat.zero_mul,Nat.add_zero]
    exact peak

private def append (a : Block) {b : Block} (kept : a.appends = true) (tail : Extra b) :
    Extra (.seq a b) where
  added := .add (a.bound false) tail.added
  fresh := tail.fresh
  valid := by
    intro rs n size f k mark
    have peak := (a.valid rs n size f k).2
    simp only [Block.code,Prog.run,Prog.thenRun,guardRunning_run,Formula.eval]
    split
    · dsimp only
      omega
    · have zero := (a.mark_eq rs f k kept).trans mark
      have bound := tail.valid rs n size _ (((a.code rs).run sem f k).2.cells.remaining k) zero
      omega

private def choose (g : Test) {a b : Block} (yes : Extra a) (no : Extra b) :
    Extra (.branch g a b) where
  added := .worst yes.added no.added
  fresh := .worst yes.fresh no.fresh
  valid := by
    intro rs n size f k mark
    have same := g.choose_sink rs f
    simp only [Block.code,Prog.run,Prog.thenRun,sem,Formula.eval]
    cases he : g.choose rs f with
    | inl s =>
      rw [he] at same
      change s.sink = f.sink at same
      have h := yes.valid rs n size s ((Usage.tick g.cost).cells.remaining k) (same ▸ mark)
      rw [same] at h
      simp only [Sum.elim_inl]
      omega
    | inr s =>
      rw [he] at same
      change s.sink = f.sink at same
      have h := no.valid rs n size s ((Usage.tick g.cost).cells.remaining k) (same ▸ mark)
      rw [same] at h
      simp only [Sum.elim_inr]
      omega

private def extra : (b : Block) → Extra b
  | .branch g a b => choose g (extra a) (extra b)
  | .seq (.step (.finish (.lit w))) b =>
    if h : w = 0 then discard w h b else ordinary _
  | .seq a b => if h : a.appends then append a h (extra b) else ordinary _
  | b => ordinary b

/-- The rollback and success cases often have the same slope and
different constant suffixes. Emit a single price when one dominates. -/
private def peak (a b : Loan.Bound) : Loan.Bound :=
  if Loan.Compare.aligned b a then a
  else if Loan.Compare.aligned a b then b
  else a.choice b

private theorem peak_eval (a b : Loan.Bound) (n : Nat) :
    (peak a b).eval n = max (a.eval n) (b.eval n) := by
  unfold peak
  split
  · exact (Nat.max_eq_left (Loan.Compare.aligned_sound ‹_› n)).symm
  split
  · exact (Nat.max_eq_right (Loan.Compare.aligned_sound ‹_› n)).symm
  · exact Loan.Bound.eval_choice n a b

private def width (readers params : List String) {body : Block} (price : Extra body) :
    Width readers params body where
  inferred := peak price.added.bound price.fresh.bound
  quote := .exact _
  valid := by
    intro rs args n size
    have h := price.valid rs n size (Frame.start readers params rs args) 0 rfl
    simpa only [peak_eval,Formula.bound_eval,Frame.start,Sink.empty,Nat.zero_add] using h

end Checkpoint

/-- A checked width for speculative output and its continuation. Keep
structural pricing when the prefix might commit output or exit early. -/
def checkpointWidth (readers params : List String) (spec post : Block) :
    Width readers params (.seq spec post) :=
  if h : spec.appends = true ∧ spec.exits = false then
    Checkpoint.width readers params (Checkpoint.append spec h.1 (Checkpoint.extra post))
  else Width.structural readers params (.seq spec post)

end Lorenz.Stream
