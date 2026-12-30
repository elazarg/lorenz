import Lorenz.Stream.Sound
import Lorenz.Stream.Index

/-!
# Executing stream passes

Compile each block once before the first visit. A scan closes over its
visit count and its body, so a nested scan need not recompute reader
lengths. A break bypasses both the next advance and the remaining visits.
Indexed probes and read-only calls share one lazy table for the pass.

Every stream instruction charges only steps. Accumulate their sum and
construct the full usage once, at the end of the pass.
-/
namespace Lorenz.Stream.Fast
open Scalar (Word)

private abbrev Exec := Frame → Nat → Frame × Nat

-- Expand these functions at closure construction so expression prices
-- and guard selection are computed once per block, outside the loop.
@[macro_inline] private def step (a : Act) : Exec :=
  let cost := a.cost
  fun f n => (a.apply f, n + cost)

@[macro_inline] private def call {rs : Readers} (cache : Index rs) (c : ReadCall) : Exec :=
  let cost := c.cost rs
  let invoke := cache.call c
  fun f n => (invoke.get.apply f, n + cost)

private def follow (x y : Exec) : Exec := fun f n =>
  let r := x f n
  y r.1 r.2

@[macro_inline] private def guarded (exits : Bool) (x : Exec) : Exec :=
  if exits then fun f n => if f.stopped then (f, n) else x f n else x

@[macro_inline] private def branch (rs : Readers) (cache : Index rs) (g : Test) (x y : Exec) : Exec :=
  let cost := g.cost
  let choose := cache.choose g
  fun f n => match choose f with
    | .inl t => x t (n + cost)
    | .inr t => y t (n + cost)

private def loop (exits : Bool) (visit : Exec) : Nat → Exec
  | 0, f, n => (f, n)
  | left+1, f, n =>
    if exits && f.stopped then (f, n) else
      let r := visit f n
      loop exits visit left r.1 r.2

/-- Compute the need for a guard while traversing the block once. -/
private def compile (rs : Readers) (cache : Index rs) : Block → Bool × Exec
  | .skip => (false, fun f n => (f, n))
  | .call c => (false, call cache c)
  | .step a => ((Block.step a).exits, step a)
  | .seq a b =>
    let x := compile rs cache a
    let y := compile rs cache b
    if x.1 then (true, follow x.2 (guarded true y.2))
    else (y.1, follow x.2 y.2)
  | .branch g a b =>
    let x := compile rs cache a
    let y := compile rs cache b
    (x.1 || y.1, branch rs cache g x.2 y.2)
  | .scan s b =>
    let body := compile rs cache b
    let visit := follow (step (.advance s)) body.2
    let visits := loop body.1 visit (s.visits rs)
    (false, follow (step (.enter (s.inputs rs))) (follow visits (step .leave)))

private def Correct (x : Exec) (p : Code) : Prop :=
  ∀ f k n, ∃ cost, p.run sem f k = ((x f n).1, .tick cost) ∧ (x f n).2 = n + cost

private theorem step_ok (a : Act) : Correct (step a) (.prim (.step a)) :=
  fun _ _ _ => ⟨a.cost, rfl, rfl⟩

variable {x y : Exec} {p q : Code}

private theorem Correct.seq (a : Correct x p) (b : Correct y q) :
    Correct (follow x y) (.seq p q) := by
  intro f k n
  obtain ⟨u, first, charged⟩ := a f k n
  obtain ⟨v, last, paid⟩ := b (x f n).1 ((Usage.tick u).cells.remaining k) (x f n).2
  refine ⟨u + v, ?_, ?_⟩
  · simp only [Prog.run, Prog.thenRun, first, last, Usage.tick_seq, follow]
  · rw [follow, paid, charged, Nat.add_assoc]

private theorem guarded_apply (exits : Bool) (x : Exec) (f : Frame) (n : Nat) :
    guarded exits x f n = if exits && f.stopped then (f, n) else x f n := by
  cases exits <;> rfl

private theorem Correct.guard (a : Correct x p) (exits : Bool) :
    Correct (guarded exits x) (guardRunning exits p) := by
  intro f k n
  rw [guardRunning_run, guarded_apply]
  split
  · exact ⟨0, rfl, rfl⟩
  · exact a f k n

private theorem branch_ok (rs : Readers) (g : Test) (a : Correct x p) (b : Correct y q) :
    Correct (branch rs (cached rs) g x y) (.seq (.prim (.test rs g)) (.branch p q)) := by
  intro f k n
  simp only [Prog.run, Prog.thenRun, sem, branch, Index.choose_eq]
  cases g.choose rs f with
  | inl t =>
    obtain ⟨u, first, charged⟩ := a t ((Usage.tick g.cost).cells.remaining k) (n + g.cost)
    exact ⟨g.cost + u, by simp only [Sum.elim_inl, first, Usage.tick_seq],
      charged.trans (Nat.add_assoc ..)⟩
  | inr t =>
    obtain ⟨u, first, charged⟩ := b t ((Usage.tick g.cost).cells.remaining k) (n + g.cost)
    exact ⟨g.cost + u, by simp only [Sum.elim_inr, first, Usage.tick_seq],
      charged.trans (Nat.add_assoc ..)⟩

private theorem loop_ok (a : Correct x p) (exits : Bool) (left : Nat) :
    Correct (loop exits x left) (.loop left (guardRunning exits p)) := by
  induction left with
  | zero => exact fun _ _ _ => ⟨0, rfl, rfl⟩
  | succ left ih =>
    intro f k n
    by_cases stop : (exits && f.stopped) = true
    · obtain ⟨enabled, halt⟩ := Bool.and_eq_true_iff.mp stop
      simp only [Prog.run, iter_stopped enabled halt, loop, stop, ite_true]
      exact ⟨0, rfl, rfl⟩
    · have ok := ((a.guard exits).seq ih) f k n
      simp only [follow, guarded_apply, stop] at ok
      simp only [loop, stop]
      exact ok

private theorem compile_ok (rs : Readers) (b : Block) :
    (compile rs (cached rs) b).1 = b.exits ∧ Correct (compile rs (cached rs) b).2 (b.code rs) := by
  induction b with
  | skip => exact ⟨rfl, fun _ _ _ => ⟨0, rfl, rfl⟩⟩
  | call c =>
    refine ⟨rfl, fun f _ _ => ⟨c.cost rs, ?_, rfl⟩⟩
    simp only [Block.code, Prog.run, sem, compile, call, Index.call_eq]
  | step a => exact ⟨rfl, step_ok a⟩
  | seq a b x y =>
    cases h : a.exits <;> simp only [compile, Block.exits, Block.code, x.1, y.1, h,
      Bool.false_eq_true, ite_false, ite_true, Bool.true_or, Bool.false_or, true_and]
    · exact x.2.seq y.2
    · exact x.2.seq (y.2.guard true)
  | branch g a b x y =>
    simp only [compile, Block.exits, Block.code, x.1, y.1, true_and]
    exact branch_ok rs g x.2 y.2
  | scan s b body =>
    simp only [compile, Block.exits, Block.code, body.1, true_and]
    have visits := loop_ok ((step_ok (.advance s)).seq body.2) b.exits (s.visits rs)
    exact (step_ok (.enter (s.inputs rs))).seq (visits.seq (step_ok .leave))

def eval (rs : Readers) (b : Block) (f : Frame) : Frame × Usage :=
  let (out, ticks) := (compile rs (cached rs) b).2 f 0
  (out, .tick ticks)

theorem eval_eq (rs : Readers) (b : Block) (f : Frame) (k : Nat) :
    (b.code rs).run sem f k = eval rs b f := by
  obtain ⟨cost, result, paid⟩ := (compile_ok rs b).2 f k 0
  simp only [eval, result, paid, Nat.zero_add]

def pass (f : Func) (rs : Readers) (args : List Word) : Frame × Usage :=
  eval rs f.body (f.start rs args)

@[csimp] theorem pass_eq : @Func.pass = @pass := by
  funext f rs args
  exact eval_eq rs f.body (f.start rs args) 0

def run (f : Func) (rs : Readers) (args : List Word) : List Word × Word :=
  let result := (pass f rs args).1
  (result.output.reverse, result.env "$result")

@[csimp] theorem run_eq : @Func.run = @run := by
  funext f rs args
  rw [Func.run, pass_eq]
  rfl

end Lorenz.Stream.Fast
