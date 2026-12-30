import Lorenz.Stream.Until

/-! Lift a visit that depends on the current word to an uninterrupted
scan. The invariant sees the enclosing cursors through their preservation.
A visit's exact charge can depend on the data. -/
namespace Lorenz.Library.Frequencies
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def cost (rs : Readers) (b : Block) (f : Frame) := ((b.code rs).run sem f 0).2

theorem cost_eq (rs : Readers) (b : Block) (f : Frame) (k : Nat) :
    ((b.code rs).run sem f k).2 = cost rs b f := by
  rw [cost,Fast.eval_eq,Fast.eval_eq]

theorem cost_seq (rs : Readers) (a b : Block) (f : Frame) (closed : a.exits = false) :
    cost rs (.seq a b) f = (cost rs a f).seq (cost rs b (exec rs a f)) := by
  unfold cost
  rw [Block.code,closed]
  exact congrArg (Usage.seq _) (cost_eq rs b _ _)

variable {α : Type}

def Visit (rs : Readers) (name : String) (b : Block) (inv : Env → Sink → α → Prop)
    (step : α → Word → α) (fee : Word → Nat) : Prop :=
  ∀ (f : Frame) a x, inv f.env f.sink a →
    let start := f.write name x
    let t := exec rs b start
    inv t.env t.sink (step a x) ∧ t.cursors = f.cursors ∧ cost rs b start = .tick (fee x)

/-- Enter once. Each word then pays one advance and its own branch cost. -/
theorem fold_cost {rs : Readers} {name : String} {b : Block} {inv : Env → Sink → α → Prop}
    {step : α → Word → α} {fee : Word → Nat} {a : α}
    (visit : Visit rs name b inv step fee) (closed : b.exits = false)
    (i : Nat) (f : Frame) (ready : inv f.env f.sink a) :
    let scan := Block.scan (.each i name) b
    let xs := readAt rs i
    let t := exec rs scan f
    inv t.env t.sink (xs.foldl step a) ∧ t.cursors = f.cursors ∧
      cost rs scan f = .tick (1 + (xs.map (fun x => 1 + fee x)).sum) := by
  let loop : Code := .seq (.prim (.step (.advance (.each i name)))) (b.code rs)
  have go (xs : List Word) (s : Frame) (u : Nat) (v : α)
      (cursor : s.cursors = (xs,[]) :: f.cursors) (ok : inv s.env s.sink v) :
      let t := Prog.iter (loop.run sem) xs.length s u
      inv t.1.env t.1.sink (xs.foldl step v) ∧ t.1.cursors = ([],[]) :: f.cursors ∧
        t.2 = Usage.tick (xs.map (fun x => 1 + fee x)).sum := by
    induction xs generalizing s u v with
    | nil => exact ⟨ok,cursor,rfl⟩
    | cons x xs ih =>
      let next := {s with cursors := (xs,[]) :: f.cursors}
      have advance : (Scan.each i name).advance s = next.write name x := by
        simp [Scan.advance,cursor,next]
      obtain ⟨update,cur,paid⟩ := visit next v x ok
      have one : loop.run sem s u = (exec rs b (next.write name x),Usage.tick (1 + fee x)) := by
        simp only [loop,Prog.run,Prog.thenRun,sem,Act.apply,advance,exec_eq,cost_eq,paid,
          Act.cost,Scan.stepCost,Usage.tick_seq]
      simp only [List.length_cons,Prog.iter,Prog.thenRun,one,List.foldl_cons,
        List.map_cons,List.sum_cons]
      obtain ⟨done,tail,rest⟩ := ih _ ((Usage.tick (1 + fee x)).cells.remaining u) _ cur update
      exact ⟨done,tail,by rw [rest,Usage.tick_seq]⟩
  let xs := readAt rs i
  let s := {f with cursors := (xs,[]) :: f.cursors}
  let t := Prog.iter (loop.run sem) xs.length s ((Usage.tick 1).cells.remaining 0)
  obtain ⟨done,tail,paid⟩ := go xs s ((Usage.tick 1).cells.remaining 0) a rfl ready
  dsimp only
  unfold exec cost
  rw [Block.code,closed]
  refine ⟨done,?_,?_⟩
  · change t.1.cursors.tail = _
    rw [show t.1.cursors = _ from tail]
    rfl
  · change (Usage.tick 1).seq (t.2.seq (.tick 0)) = _
    rw [show t.2 = _ from paid,Usage.tick_seq,Nat.add_zero,Usage.tick_seq]

end Lorenz.Library.Frequencies
