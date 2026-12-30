import Lorenz.Stream.Until
import Lorenz.ScalarSize

/-!
# Independence from the enclosing cursors

A scan can push a private cursor, use it, and pop it. A raw advance
outside this pattern could read an enclosing cursor. Exclude such
actions before treating a block as a step over just locals and output.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

private abbrev Stack := List (List Word × List Word)

private def Neutral (p : Prog Op Frame Frame) :=
  ∀ (f : Frame) (cs : Stack) k j, let x := (p.run sem f k).1
    x.cursors = f.cursors ∧ (p.run sem {f with cursors := cs} j).1 = {x with cursors := cs}

variable {p q : Prog Op Frame Frame}

private theorem Neutral.seq (a : Neutral p) (b : Neutral q) : Neutral (.seq p q) := by
  intro f cs k j
  obtain ⟨keep,same⟩ := a f cs k j
  simp only [Prog.run,Prog.thenRun,same]
  exact (b _ _ _ _).imp_left (·.trans keep)

private theorem Neutral.branch (a : Neutral p) (b : Neutral q) (rs : Readers) (g : Test) :
    Neutral (.seq (.prim (.test rs g)) (.branch p q)) := by
  intro f cs k j
  simp only [Prog.run,Prog.thenRun,sem]
  cases g with
  | cond e =>
    by_cases h : (e.eval f.env != 0) = true <;>
      simp only [Test.choose,env_mk,h,ite_true,Sum.elim_inl]
    · exact a f cs _ _
    · exact b f cs _ _
  | _ =>
    simp only [Test.choose,env_mk] <;> split <;>
      simp only [Sum.elim_inl,Sum.elim_inr] <;>
      first | exact a _ cs _ _ | exact b _ cs _ _

private def Paired (xs ys : Stack) (f g : Frame) :=
  ∃ t, f.cursors = t :: xs ∧ g = {f with cursors := t :: ys}

private theorem Paired.advance {xs ys : Stack} {f g : Frame}
    (h : Paired xs ys f g) (s : Scan) : Paired xs ys (s.advance f) (s.advance g) := by
  obtain ⟨⟨l,r⟩,cursor,rfl⟩ := h
  have same (x y : String) (u v : Word) :
      (({f with cursors := (l,r) :: ys}.write x u).write y v).env =
        ((f.write x u).write y v).env := rfl
  cases s <;> simp only [Scan.advance,cursor,same,Paired] <;>
    first | exact ⟨_,cursor,rfl⟩ | exact ⟨_,rfl,rfl⟩ | split <;> exact ⟨_,rfl,rfl⟩

private theorem Neutral.scan (a : Neutral p) (rs : Readers) (s : Scan) (exits : Bool) :
    Neutral (.seq (.prim (.step (.enter (s.inputs rs))))
      (.seq (.loop (s.visits rs) (guardRunning exits (.seq (.prim (.step (.advance s))) p)))
        (.prim (.step .leave)))) := by
  let visit := guardRunning exits (.seq (.prim (.step (.advance s))) p)
  have step (xs ys : Stack) (f g : Frame) (k j : Nat) (h : Paired xs ys f g) :
      Paired xs ys (visit.run sem f k).1 (visit.run sem g j).1 := by
    have same : f.stopped = g.stopped := by obtain ⟨_,_,rfl⟩ := h; rfl
    simp only [visit,guardRunning_run,same]
    split
    · exact h
    · obtain ⟨t,head,right⟩ := h.advance s
      simp only [Prog.run,Prog.thenRun,sem,Act.apply,right]
      obtain ⟨hold,eq⟩ := a (s.advance f) (t::ys)
        ((Usage.tick (Act.advance s).cost).cells.remaining k)
        ((Usage.tick (Act.advance s).cost).cells.remaining j)
      exact ⟨t,hold.trans head,eq⟩
  have loop (n : Nat) (xs ys : Stack) (f g : Frame) (k j : Nat) (h : Paired xs ys f g) :
      Paired xs ys ((Prog.loop n visit).run sem f k).1 ((Prog.loop n visit).run sem g j).1 := by
    induction n generalizing f g k j with
    | zero => exact h
    | succ n ih => exact ih _ _ _ _ (step xs ys f g k j h)
  intro f cs k j
  obtain ⟨t,head,right⟩ := loop (s.visits rs) f.cursors cs
    ((Act.enter (s.inputs rs)).apply f) ((Act.enter (s.inputs rs)).apply {f with cursors := cs})
    ((Usage.tick 1).cells.remaining k) ((Usage.tick 1).cells.remaining j) ⟨_,rfl,rfl⟩
  constructor
  · exact congrArg List.tail head
  · exact congrArg Act.leave.apply right

def Independent (b : Block) := ∀ rs, Neutral (b.code rs)

def independent : (b : Block) → Check (PLift (Independent b))
  | .skip | .call _ => return ⟨fun _ _ _ _ _ => ⟨rfl,rfl⟩⟩
  | .step .leave | .step (.enter _) | .step (.advance _) => failure
  | .step (.assign ..) | .step (.emit _) | .step (.finish _) | .step .stop =>
    return ⟨fun _ _ _ _ _ => ⟨rfl,rfl⟩⟩
  | .step (.countDown x) => return ⟨by
    intro rs f cs k j
    simp only [Block.code,Prog.run,sem,Act.apply,env_mk]
    by_cases zero : f.env x = 0 <;> simp only [zero,ite_false,ite_true] <;>
      constructor <;> first | rfl | trivial⟩
  | .step (.update i x e y) => return ⟨by
    intro rs f cs k j
    simp only [Block.code,Prog.run,sem,Act.apply,env_mk]
    split <;> exact ⟨rfl,rfl⟩⟩
  | .seq b c => do
    visit
    let ⟨x⟩ ← independent b
    let ⟨y⟩ ← independent c
    return ⟨fun rs => (x rs).seq (by
      intro f cs k j
      rw [guardRunning_run,guardRunning_run]
      split
      · exact ⟨rfl,rfl⟩
      · exact y rs _ _ _ _)⟩
  | .branch g b c => do
    visit
    let ⟨x⟩ ← independent b
    let ⟨y⟩ ← independent c
    return ⟨fun rs => (x rs).branch (y rs) rs g⟩
  | .scan s b => do
    visit
    let ⟨x⟩ ← independent b
    return ⟨fun rs => (x rs).scan rs s _⟩

theorem Independent.cursors {b : Block} (h : Independent b) (rs : Readers) (f : Frame) :
    (exec rs b f).cursors = f.cursors := (h rs f [] 0 0).1

theorem Independent.change {b : Block} (h : Independent b) (rs : Readers) (f : Frame)
    (cs : List (List Word × List Word)) :
    exec rs b {f with cursors := cs} = {exec rs b f with cursors := cs} :=
  (h rs f cs 0 0).2

end Lorenz.Stream.Fusion
