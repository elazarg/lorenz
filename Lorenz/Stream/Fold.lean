import Lorenz.Stream.Sound

/-!
# Reducing an uninterrupted stream scan to a left fold

Choose the registers and output visible to a specification. Prove the
state transition for a single visit, preserving the enclosing cursors.
The step may inspect any of the fixed readers, including other tables.
-/
namespace Lorenz.Stream.Fold
open Scalar

variable {α : Type}

/-- Cursor movement and clearing a break marker cannot change this view.
The output stack holds the most recently emitted word first. -/
def observe (project : Env → List Word → α) (f : Frame) : α :=
  project f.env f.output

def Implements (rs : Readers) (binder : String) (body : Block)
    (project : Env → List Word → α) (step : α → Word → α) : Prop :=
  ∀ (f : Frame) x k,
    let result := ((body.code rs).run sem (f.write binder x) k).1
    observe project result = step (observe project f) x ∧ result.cursors = f.cursors

theorem scanned {rs : Readers} {binder : String} {body : Block}
    {project : Env → List Word → α} {step : α → Word → α}
    (h : Implements rs binder body project step) (noBreak : body.exits = false)
    (i : Nat) (f : Frame) (k : Nat) :
    observe project (((Block.scan (.each i binder) body).code rs).run sem f k).1 =
      (readAt rs i).foldl step (observe project f) := by
  let visit : Code := .seq (.prim (.step (.advance (.each i binder)))) (body.code rs)
  have go (ws : List Word) (s : Frame) (u : Nat) (cursor : s.cursors = (ws,[]) :: f.cursors) :
      observe project (Prog.iter (visit.run sem) ws.length s u).1 =
        ws.foldl step (observe project s) := by
    induction ws generalizing s u with
    | nil => rfl
    | cons x ws ih =>
      let next := {s with cursors := (ws,[]) :: f.cursors}
      have advance : (Scan.each i binder).advance s = next.write binder x := by
        simp [Scan.advance, cursor, next]
      have one := h next x ((Usage.tick 1).cells.remaining u)
      have visit_eq : observe project (visit.run sem s u).1 = step (observe project s) x ∧
          (visit.run sem s u).1.cursors = (ws,[]) :: f.cursors := by
        simp only [visit, Prog.run, Prog.thenRun, sem, Act.apply, advance]
        exact one
      simp only [List.length_cons, Prog.iter, Prog.thenRun, List.foldl_cons]
      rw [ih _ _ visit_eq.2, visit_eq.1]
  rw [Block.code, noBreak]
  let xs := readAt rs i
  exact go xs {f with cursors := (xs,[]) :: f.cursors} ((Usage.tick 1).cells.remaining k) rfl

/-- A common projection for transducers with one state word. -/
abbrev Registers := Word × List Word

def register (key : String) (env : Env) (out : List Word) : Registers := (env key, out)

theorem env_mk (f : Frame) o c stopped :
    Frame.env ⟨f.vars, o, c, stopped⟩ = f.env := rfl

theorem output_push (f : Frame) (x : Word) vars cursors stopped :
    Frame.output ⟨vars, f.sink.push x, cursors, stopped⟩ = x :: f.output := f.sink.push_data x

theorem output_write (f : Frame) k x : (f.write k x).output = f.output := rfl
theorem cursors_write (f : Frame) k x : (f.write k x).cursors = f.cursors := rfl

end Lorenz.Stream.Fold
