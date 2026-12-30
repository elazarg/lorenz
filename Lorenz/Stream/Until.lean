import Lorenz.Stream.Fold
import Lorenz.Stream.Fast

/-!
# Scans with an early exit

The invariant sees the live words and the sink. The scan handles cursors
and the stop flag separately, so a proof applies inside an enclosing scan.

Choose an abstract state, an invariant, and a step returning the updated
state and a stop bit. Prove `ImplementsUntil` with `open scoped Fold.Steps in`
on the visit lemma. Then `scannedUntil` lifts it to any reader. See
`Proofs.PayoutPolicy` for a two-word record with a local break.
-/
namespace Lorenz.Stream.Fold
open Scalar

variable {α : Type}

theorem stopped_write (f : Frame) k x : (f.write k x).stopped = f.stopped := rfl
theorem sink_write (f : Frame) k x : (f.write k x).sink = f.sink := rfl

/-- The state returned by the visit that breaks is the final state. -/
def foldUntil (step : α → Word → α × Bool) : α → List Word → α
  | a, [] => a
  | a, x :: xs =>
    let r := step a x
    if r.2 then r.1 else foldUntil step r.1 xs

def ImplementsUntil (rs : Readers) (binder : String) (body : Block)
    (inv : Env → Sink → α → Prop) (step : α → Word → α × Bool) : Prop :=
  ∀ (f : Frame) a x k, f.stopped = false → inv f.env f.sink a →
    let out := ((body.code rs).run sem (f.write binder x) k).1
    inv out.env out.sink (step a x).1 ∧ out.cursors = f.cursors ∧ out.stopped = (step a x).2

/-- Prove a single visit on a live frame. A local break suppresses all
remaining visits and the enclosing frame is ready to run again. -/
theorem scannedUntil {rs : Readers} {binder : String} {body : Block}
    {inv : Env → Sink → α → Prop} {step : α → Word → α × Bool}
    (h : ImplementsUntil rs binder body inv step)
    (i : Nat) (f : Frame) (k : Nat) {a : α} (active : f.stopped = false)
    (init : inv f.env f.sink a) :
    let out := (((Block.scan (.each i binder) body).code rs).run sem f k).1
    inv out.env out.sink (foldUntil step a (readAt rs i)) ∧
      out.cursors = f.cursors ∧ out.stopped = false := by
  let visit : Code := .seq (.prim (.step (.advance (.each i binder)))) (body.code rs)
  let loop := (guardRunning body.exits visit).run sem
  have go (ws : List Word) (s : Frame) (u : Nat) (b : α)
      (cursor : s.cursors = (ws,[]) :: f.cursors)
      (live : s.stopped = false) (ok : inv s.env s.sink b) :
      let t := (Prog.iter loop ws.length s u).1
      inv t.env t.sink (foldUntil step b ws) ∧ t.cursors.tail = f.cursors := by
    induction ws generalizing s u b with
    | nil => exact ⟨ok, by simp [Prog.iter, cursor]⟩
    | cons x ws ih =>
      let next := {s with cursors := (ws,[]) :: f.cursors}
      have advance : (Scan.each i binder).advance s = next.write binder x := by
        simp [Scan.advance, cursor, next]
      have eq : (loop s u).1 = ((body.code rs).run sem (next.write binder x)
          ((Usage.tick 1).cells.remaining u)).1 := by
        simp [loop, guardRunning_run, live, visit, Prog.run, Prog.thenRun, sem, Act.apply,
          advance, Act.cost, Scan.stepCost]
      have one : inv (loop s u).1.env (loop s u).1.sink (step b x).1 ∧
          (loop s u).1.cursors = (ws,[]) :: f.cursors ∧ (loop s u).1.stopped = (step b x).2 := by
        rw [eq]
        exact h next b x _ live ok
      simp only [List.length_cons, Prog.iter, Prog.thenRun, foldUntil]
      cases quit : (step b x).2 with
      | false =>
        exact ih _ _ _ one.2.1 (one.2.2.trans quit) one.1
      | true =>
        have halt := one.2.2.trans quit
        have exits : body.exits = true := by
          rw [eq] at halt
          exact body.exits_of_stopped rs (next.write binder x) _ live halt
        rw [show Prog.iter loop ws.length (loop s u).1 _ = _ from
          iter_stopped exits halt visit _ _]
        exact ⟨one.1, by simp [one.2.1]⟩
  let xs := readAt rs i
  have result := go xs {f with cursors := (xs,[]) :: f.cursors}
    ((Usage.tick 1).cells.remaining k) a rfl active init
  exact ⟨result.1, result.2, rfl⟩

/-- Isolate the frame component of a pass. Execution is independent
of the initial cell allowance, as shown by `Fast.eval_eq`. -/
def exec (rs : Readers) (b : Block) (f : Frame) := ((b.code rs).run sem f 0).1

theorem exec_eq (rs : Readers) (b : Block) (f : Frame) (k : Nat) :
    ((b.code rs).run sem f k).1 = exec rs b f := by
  rw [exec,Fast.eval_eq,Fast.eval_eq]

theorem exec_seq (rs : Readers) (a b : Block) (f : Frame) :
    exec rs (.seq a b) f =
      let t := exec rs a f
      if a.exits && t.stopped then t else exec rs b t := by
  unfold exec
  simp only [Block.code,Prog.run,Prog.thenRun,guardRunning_run]
  split <;> simp only [exec_eq]

theorem exec_skip (rs : Readers) (f : Frame) : exec rs .skip f = f := rfl

theorem exec_step (rs : Readers) (a : Act) (f : Frame) : exec rs (.step a) f = a.apply f := rfl

theorem exec_if (rs : Readers) (e : Expr) (a b : Block) (f : Frame) :
    exec rs (.branch (.cond e) a b) f =
      if e.eval f.env != 0 then exec rs a f else exec rs b f := by
  unfold exec
  simp only [Block.code,Prog.run,Prog.thenRun,sem,Test.choose]
  split <;> simp only [Sum.elim_inl,Sum.elim_inr,exec_eq]

theorem exec_probe (rs : Readers) (i : Nat) (e : Expr) (key : String)
    (a b : Block) (f : Frame) :
    exec rs (.branch (.probe i e key) a b) f =
      match (readAt rs i)[(e.eval f.env).toNat]? with
      | some x => exec rs a (f.write key x)
      | none => exec rs b f := by
  unfold exec
  simp only [Block.code,Prog.run,Prog.thenRun,sem,Test.choose]
  cases (readAt rs i)[(e.eval f.env).toNat]? <;> simp only [Sum.elim_inl,Sum.elim_inr,exec_eq]

/- `open scoped Fold.Steps in` reduces one visit by the rules above.
Nested scans stay intact for the author's scan lemmas. -/
namespace Steps
attribute [scoped simp] exec_eq exec_seq exec_skip exec_if exec_probe exec_step Block.exits
  Act.apply Expr.eval Expr.run Bin.eval Frame.env_write env_mk cursors_write stopped_write sink_write
  output_push output_write
end Steps

end Lorenz.Stream.Fold
