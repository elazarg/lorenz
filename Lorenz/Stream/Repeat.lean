import Lorenz.Stream.Until

/-!
# Reasoning about a counted repetition

A visit returns a new state and a stop bit. A proof can forget the
private countdown and work directly with the original number of visits.
-/
namespace Lorenz.Stream.Fold
open Scalar

variable {α : Type}

/-- A break retains the result of the visit that took it. -/
def repeatUntil (step : α → α × Bool) : Nat → α → α
  | 0, a => a
  | n+1, a => if (step a).2 then (step a).1 else repeatUntil step n (step a).1

/-- Prove a visit on an active frame. The loop handles the stop flag and
leaves any enclosing cursors in place. -/
def Repeats (rs : Readers) (b : Block) (inv : Env → Sink → α → Prop)
    (step : α → α × Bool) : Prop :=
  ∀ f : Frame, ∀ a, f.stopped = false → inv f.env f.sink a →
    let out := exec rs b f
    inv out.env out.sink (step a).1 ∧ out.cursors = f.cursors ∧ out.stopped = (step a).2

variable {rs : Readers} {b : Block} {inv : Env → Sink → α → Prop} {step : α → α × Bool}

theorem times (h : Repeats rs b inv step) (n : Nat) (f : Frame) {a : α}
    (live : f.stopped = false) (init : inv f.env f.sink a) :
    let out := exec rs (.scan (.times n) b) f
    inv out.env out.sink (repeatUntil step n a) ∧
      out.cursors = f.cursors ∧ out.stopped = false := by
  let visit : Code := .seq (.prim (.step (.advance (.times n)))) (b.code rs)
  let loop := (guardRunning b.exits visit).run sem
  have go (fuel : Nat) (s : Frame) (u : Nat) (v : α)
      (active : s.stopped = false) (ok : inv s.env s.sink v) :
      let t := (Prog.iter loop fuel s u).1
      inv t.env t.sink (repeatUntil step fuel v) ∧ t.cursors = s.cursors := by
    induction fuel generalizing s u v with
    | zero => exact ⟨ok, rfl⟩
    | succ fuel ih =>
      have advance : (Scan.times n).advance s = s := by
        unfold Scan.advance
        split <;> rfl
      have eq : (loop s u).1 = exec rs b s := by
        simp only [loop, guardRunning_run, active, Bool.and_false, Bool.false_eq_true, ite_false,
          visit, Prog.run, Prog.thenRun, sem, Act.apply, advance, exec_eq]
      have one := h s v active ok
      simp only [Prog.iter, Prog.thenRun, repeatUntil]
      cases quit : (step v).2 with
      | false =>
        rw [eq]
        exact ⟨(ih _ _ _ (one.2.2.trans quit) one.1).1,
          (ih _ _ _ (one.2.2.trans quit) one.1).2.trans one.2.1⟩
      | true =>
        have halt := one.2.2.trans quit
        have exits : b.exits = true := b.exits_of_stopped rs s 0 active halt
        rw [eq]
        rw [show Prog.iter loop fuel (exec rs b s) _ = _ from
          iter_stopped exits halt visit _ _]
        exact ⟨one.1, one.2.1⟩
  have result := go n { f with cursors := ([],[]) :: f.cursors }
    ((Usage.tick 1).cells.remaining 0) a live init
  exact ⟨result.1, congrArg List.tail result.2, rfl⟩

/-- Every field of a scheduled row lies in the reader, even if the final
words of the reader do not form a complete row. -/
theorem rowIndex_lt {n d j k : Nat} (visit : j < n / d) (field : k < d) :
    j * d + k < n := by
  have last := (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt field)).mp (Nat.succ_le_of_lt visit)
  rw [Nat.succ_mul] at last
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left field _) last

/-- A row schedule is an ordinary repetition once the reader is known.
The equivalence includes breaks, the enclosing cursors and the exact charge. -/
theorem rows_eq_times (rs : Readers) (i d : Nat) (b : Block) (f : Frame) (k : Nat) :
    ((Block.scan (.rows i d) b).code rs).run sem f k =
      ((Block.scan (.times ((readAt rs i).length / d)) b).code rs).run sem f k := by
  let n := (readAt rs i).length / d
  have same : (guardRunning b.exits (.seq (.prim (.step (.advance (.rows i d))))
      (b.code rs))).run sem = (guardRunning b.exits (.seq (.prim (.step (.advance (.times n))))
      (b.code rs))).run sem := by
    funext s u
    have advance : (Scan.times n).advance s = s := by unfold Scan.advance; split <;> rfl
    simp only [guardRunning_run, Prog.run, Prog.thenRun, sem, Act.apply, Act.cost,
      Scan.advance_rows, advance, Scan.stepCost]
  simp only [Block.code, Prog.run, Prog.thenRun, Scan.inputs, Scan.visits, same, n]

private def ticking (step : α → α × Bool) (s : Word × α) : (Word × α) × Bool :=
  if s.1 = 0 then (s,true) else ((s.1 - 1,(step s.2).1),(step s.2).2)

private theorem ticks (step : α → α × Bool) (fuel : Nat) (w : Word) (a : α)
    (fit : w.toNat ≤ fuel) :
    (repeatUntil (ticking step) fuel (w,a)).2 = repeatUntil step w.toNat a := by
  induction fuel generalizing w a with
  | zero =>
    rw [Nat.eq_zero_of_le_zero fit]
    rfl
  | succ fuel ih =>
    by_cases zero : w = 0
    · subst w
      simp [repeatUntil, ticking]
    have pos : 1 ≤ w.toNat := Nat.pos_of_ne_zero fun z =>
      zero (BitVec.eq_of_toNat_eq z)
    have sub : (w - 1).toNat = w.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (show (1 : Word) ≤ w from BitVec.le_def.mpr pos)]
      rfl
    have split := Nat.succ_pred_eq_of_pos pos
    conv => rhs; rw [← split, repeatUntil]
    rw [repeatUntil]
    simp only [ticking, zero, ite_false]
    cases stop : (step a).2 with
    | true => rfl
    | false =>
      exact (ih (w-1) _ (by omega)).trans (by rw [sub]; rfl)

private def tracked (key : String) (inv : Env → Sink → α → Prop)
    (env : Env) (sink : Sink) (p : Word × α) := env key = p.1 ∧ inv env sink p.2

/-- The invariant ignores the private local and the body preserves it.
The initial count is sampled before the first visit, even for a body
that overwrites all the words used to compute that count. -/
theorem countdown (h : Repeats rs b inv step) (e : Expr) (key : String)
    (hide : ∀ (s : Frame) x v, inv s.env s.sink v → inv (s.write key x).env s.sink v)
    (keep : ∀ s, s.stopped = false → (exec rs b s).env key = s.env key)
    (f : Frame) {a : α} (live : f.stopped = false) (init : inv f.env f.sink a)
    {fuel : Nat} (fit : (e.eval f.env).toNat ≤ fuel) :
    let out := exec rs (.seq (.step (.assign key e))
      (.scan (.times fuel) (.seq (.step (.countDown key)) b))) f
    inv out.env out.sink (repeatUntil step (e.eval f.env).toNat a) ∧
      out.cursors = f.cursors ∧ out.stopped = false := by
  have one : Repeats rs (.seq (.step (.countDown key)) b) (tracked key inv) (ticking step) := by
    rintro s ⟨w,v⟩ alive ⟨rfl,ok⟩
    by_cases z : s.env key = 0
    · simpa only [exec_seq, exec_step, Act.apply, Block.exits, z, ite_true, Bool.and_self,
        ticking, tracked, and_true, true_and, env_mk] using ok
    · let t := s.write key (s.env key - 1)
      have key_eq : (exec rs b t).env key = s.env key - 1 := by
        rw [keep t alive]
        simp [t, Frame.env_write]
      have next := h t v alive (hide s _ v ok)
      simp only [exec_seq, exec_step, Act.apply, Block.exits, z, ite_false, ticking,
        stopped_write, alive, Bool.and_false, Bool.false_eq_true]
      exact ⟨⟨key_eq,next.1⟩,next.2⟩
  let w := e.eval f.env
  have start : tracked key inv (f.write key w).env (f.write key w).sink (w,a) :=
    ⟨by simp [Frame.env_write], hide _ _ _ init⟩
  have result := times one fuel (f.write key w) live start
  have post := result.1.2
  rw [ticks _ _ _ _ fit] at post
  rw [exec_seq]
  exact ⟨post,result.2⟩

theorem repeated (h : Repeats rs b inv step) (e : Expr) (key : String)
    (hide : ∀ (s : Frame) x v, inv s.env s.sink v → inv (s.write key x).env s.sink v)
    (keep : ∀ s, s.stopped = false → (exec rs b s).env key = s.env key)
    (f : Frame) {a : α} (live : f.stopped = false) (init : inv f.env f.sink a) :
    let out := exec rs (.repeatWord key e b) f
    inv out.env out.sink (repeatUntil step (e.eval f.env).toNat a) ∧
      out.cursors = f.cursors ∧ out.stopped = false := by
  unfold Block.repeatWord
  split
  · exact times h _ f live init
  · exact countdown h e key hide keep f live init (repeat_limit e f.env)

private theorem copies (x : Word) (n : Nat) (ws : List Word) :
    repeatUntil (fun ys => (x :: ys,false)) n ws = List.replicate n x ++ ws := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih =>
    simp only [repeatUntil, Bool.false_eq_true, ite_false, ih]
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-- Emitting the same word many times prepends to the reversed output
stack. All other words visible to the surrounding block are unchanged. -/
theorem repeat_emit (rs : Readers) (f : Frame) (e : Expr) (key x : String)
    (fresh : x ≠ key) (live : f.stopped = false) :
    let t := exec rs (.repeatWord key e (.seq .skip (.step (.emit (.var x))))) f
    t.sink.data = List.replicate (e.eval f.env).toNat (f.env x) ++ f.sink.data ∧
      (∀ y, y ≠ key → t.env y = f.env y) ∧ t.cursors = f.cursors ∧ t.stopped = false := by
  let ok := fun (env : Env) (sink : Sink) (ws : List Word) =>
    sink.data = ws ∧ ∀ y, y ≠ key → env y = f.env y
  have h : Repeats rs (.seq .skip (.step (.emit (.var x)))) ok
      (fun ws => (f.env x :: ws,false)) := by
    rintro s _ active ⟨rfl,same⟩
    exact ⟨⟨(Sink.push_data s.sink (s.env x)).trans (congrArg (· :: s.sink.data) (same x fresh)),same⟩,rfl,active⟩
  have hide : ∀ (s : Frame) z ws, ok s.env s.sink ws → ok (s.write key z).env s.sink ws := by
    rintro s z ws ⟨data,same⟩
    exact ⟨data,fun y ne => by rw [Frame.env_write, ite_eq_right ne, same y ne]⟩
  have result := repeated h e key hide (fun _ _ => rfl) f (a := f.sink.data)
    live ⟨rfl,fun _ _ => rfl⟩
  rw [copies] at result
  exact ⟨result.1.1,result.1.2,result.2⟩

end Lorenz.Stream.Fold
