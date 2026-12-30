import Lorenz.Loan.Measured.Stream

/-!
# Measure a speculative stream pass

The pass writes into the caller's pending segment. Its private registers
track the original stream's work and the width actually emitted. A block
can leave a constant pair of increments to its enclosing block. Sequences
combine these constants until control flow can skip an increment.

The result is exact modulo the word size. A caller that needs natural
counts can use the original provider's work and width ceilings.
-/
namespace Lorenz.Stream.Measured
open Scalar Loan.Measured Fold

def width := "$width"

@[simp] theorem slot_ne_width (k : String) : slot k ≠ width := by
  intro eq
  have h := congrArg String.toList eq
  simp [slot, width] at h

@[simp] theorem width_ne_slot (k : String) : width ≠ slot k := Ne.symm (slot_ne_width k)

private def Kept (s t : Frame) :=
  ∀ k, k ≠ tally → k ≠ width → (∀ j, k ≠ slot j) → t.env k = s.env k

private structure Match (s t : Frame) : Prop where
  vars : fetch t.env = s.env
  out : t.output = s.output
  halt : t.stopped = s.stopped

private structure Fee where
  work : Nat := 0
  words : Nat := 0

private def Fee.plus (x y : Fee) : Fee :=
  ⟨x.work + y.work, x.words + y.words⟩

private def tracks (a b : Word) (pending actual : Nat) :=
  b + BitVec.ofNat 32 pending = a + BitVec.ofNat 32 actual

private theorem tracks_add {a b c : Word} {d u e v : Nat}
    (x : tracks a b d u) (y : tracks b c e v) : tracks a c (d+e) (u+v) := by
  unfold tracks at *
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_comm _ (BitVec.ofNat 32 e),
    ← BitVec.add_assoc, y, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 32 v),
    ← BitVec.add_assoc, x, BitVec.add_assoc]

/-- The two frames may have different enclosing cursors and checkpoints.
The caller's mark and unrelated registers are unchanged. -/
private structure Paid (d : Fee) (s t : Frame) (r : Frame × Usage) (u : Frame) : Prop where
  final : Match r.1 u
  kept : Kept t u
  mark : u.sink.mark = t.sink.mark
  counts : ∃ q m, r.2 = Usage.tick q ∧ r.1.output.length = s.output.length + m ∧
    tracks (t.env tally) (u.env tally) d.work q ∧ tracks (t.env width) (u.env width) d.words m

variable {s t u : Frame} {r : Frame × Usage} {d : Fee}

private theorem Paid.seq {z : Frame × Usage} {w : Frame} {e : Fee}
    (a : Paid d s t r u) (b : Paid e r.1 u z w) :
    Paid (d.plus e) s t (z.1,r.2.seq z.2) w := by
  obtain ⟨q,m,h,l,i,j⟩ := a.counts
  obtain ⟨q',m',h',l',i',j'⟩ := b.counts
  exact ⟨b.final,fun k x y z => (b.kept k x y z).trans (a.kept k x y z),
    b.mark.trans a.mark, q+q',m+m',by simp only [h,h',Usage.tick_seq],
    by simp only [l',l,Nat.add_assoc], tracks_add i i', tracks_add j j'⟩

private theorem Paid.tick (h : Match s t) (q : Nat) :
    Paid ⟨q,0⟩ s t (s,.tick q) t :=
  ⟨h,fun _ _ _ _ => rfl,rfl,q,0,rfl,rfl,rfl,rfl⟩

private structure Part (b : Block) where
  code : Block
  due : Fee
  exits : code.exits = b.exits
  run : ∀ (rs : Readers) (s t : Frame) (k : Nat), Match s t →
    let r := (b.code rs).run sem s k
    let u := exec rs code t
    Paid due s t r u ∧ r.1.cursors = s.cursors ∧ u.cursors = t.cursors

private def bump (key : String) (n : Nat) : Block :=
  if n = 0 then .skip else .step (.assign key (.bin .add (.var key) (.lit (BitVec.ofNat 32 n))))

private theorem bump_exits (key : String) (n : Nat) : (bump key n).exits = false := by
  unfold bump
  split <;> rfl

private theorem bump_ok (rs : Readers) (t : Frame) (key : String) (n : Nat) :
    let u := exec rs (bump key n) t
    u.env = put t.env key (t.env key + BitVec.ofNat 32 n) ∧ u.sink = t.sink ∧
      u.stopped = t.stopped ∧ u.cursors = t.cursors := by
  unfold bump
  split
  · subst n
    exact ⟨by funext k; simp [exec_skip,put]; rintro rfl; rfl,rfl,rfl,rfl⟩
  · exact ⟨Loan.Edit.frame_put t _ _,rfl,rfl,rfl⟩

private def charge (d : Fee) (b : Block) : Block :=
  .seq (bump tally d.work) (.seq (bump width d.words) b)

private theorem charge_exits (d : Fee) (b : Block) : (charge d b).exits = b.exits := by
  simp [charge,Block.exits,bump_exits]

private theorem tracks_paid {a b c : Word} {d v : Nat} (extra : Nat)
    (add : b = a + BitVec.ofNat 32 (extra+d)) (h : tracks b c d v) :
    tracks a c 0 (extra+v) := by
  change c + 0#32 = a + BitVec.ofNat 32 (extra+v)
  rw [BitVec.add_zero]
  apply (BitVec.add_left_inj (BitVec.ofNat 32 d)).mp
  unfold tracks at h
  rw [h,add,BitVec.ofNat_add,BitVec.ofNat_add,
    ← BitVec.add_assoc,BitVec.add_assoc (a + _),BitVec.add_comm (BitVec.ofNat 32 d),
    ← BitVec.add_assoc, BitVec.add_assoc a]

namespace Part
variable {a b : Block}

private def pay (p : Part b) (extra : Nat) :=
  charge ⟨extra + p.due.work,p.due.words⟩ p.code

private theorem pay_exits (p : Part b) (extra : Nat) :
    (p.pay extra).exits = b.exits := (charge_exits ..).trans p.exits

/-- Pay before executing the body, since the selected arm can break.
Include any work done by the enclosing visit. -/
private theorem pay_ok (p : Part b) (extra : Nat) (rs : Readers)
    (s t : Frame) (k : Nat) (h : Match s t) :
    let r := (b.code rs).run sem s k
    let v := exec rs (p.pay extra) t
    Paid {} s t (r.1,(Usage.tick extra).seq r.2) v ∧
      r.1.cursors = s.cursors ∧ v.cursors = t.cursors := by
  let z := exec rs (bump tally (extra+p.due.work)) t
  let w := exec rs (bump width p.due.words) z
  obtain ⟨a,o,l,c⟩ := bump_ok rs t tally (extra+p.due.work)
  obtain ⟨a',o',l',c'⟩ := bump_ok rs z width p.due.words
  have vars : w.env = put (put t.env tally (t.env tally + BitVec.ofNat 32 (extra+p.due.work)))
      width (t.env width + BitVec.ofNat 32 p.due.words) := by
    change z.env = _ at a
    rw [show w.env = _ from a',a]
    simp [put,show width ≠ tally by decide]
  have sink : w.sink = t.sink := o'.trans o
  have init : Match s w := by
    refine ⟨?_,?_,(l'.trans l).trans h.halt⟩
    · rw [vars,← h.vars]
      funext j
      simp [fetch,put]
    · rw [Frame.output,sink]; exact h.out
  obtain ⟨paid,c1,c2⟩ := p.run rs s w k init
  obtain ⟨q,m,used,len,work,words⟩ := paid.counts
  simp only [pay, charge, exec_seq, bump_exits, Bool.false_and, Bool.false_eq_true, ite_false]
  refine ⟨⟨paid.final,?_,paid.mark.trans (congrArg Sink.mark sink),
    extra+q,m,by rw [used,Usage.tick_seq],len,tracks_paid _ ?_ work,?_⟩,c1,c2.trans (c'.trans c)⟩
  · intro key nt nw ne
    rw [paid.kept key nt nw ne,vars]
    simp [put,nw,nt]
  · simp [vars,put,show tally ≠ width by decide]
  · simpa only [Nat.zero_add] using tracks_paid (a := t.env width) 0
      (by simp [vars,put]) words

private def silent : Part .skip :=
  ⟨.skip,{},rfl,fun _ _ _ _ h => ⟨Paid.tick h 0,rfl,rfl⟩⟩

private def assign (key : String) (e : Expr) : Part (.step (.assign key e)) := by
  refine ⟨.step (.assign (slot key) (rename e)),⟨e.cost+1,0⟩,rfl,?_⟩
  intro rs s t k h
  simp only [Block.code,Prog.run,sem,exec_step,Act.apply,eval_rename,h.vars]
  refine ⟨⟨⟨?_,h.out,h.halt⟩,?_,rfl,e.cost+1,0,rfl,rfl,?_,?_⟩,rfl,rfl⟩
  · rw [Loan.Edit.frame_put,Loan.Edit.frame_put,fetch_put,h.vars]
  · intro x _ _ ne
    simp [Frame.env_write,ne]
  · simp [tracks,Frame.env_write]
  · simp [tracks,Frame.env_write]

private def emit (e : Expr) : Part (.step (.emit e)) := by
  refine ⟨.step (.emit (rename e)),⟨e.cost+1,1⟩,rfl,?_⟩
  intro rs s t k h
  simp only [Block.code,Prog.run,sem,exec_step,Act.apply,eval_rename,h.vars]
  refine ⟨⟨⟨h.vars,?_,h.halt⟩,fun _ _ _ _ => rfl,rfl,e.cost+1,1,rfl,?_,rfl,rfl⟩,trivial,trivial⟩
  · simp only [output_push,h.out]
  · simp only [output_push,List.length_cons]

private def stop : Part (.step .stop) :=
  ⟨.step .stop,⟨1,0⟩,rfl,fun _ _ _ _ h =>
    ⟨⟨⟨h.vars,h.out,rfl⟩,fun _ _ _ _ => rfl,rfl,1,0,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

private def flush (p : Part a) : Part a where
  code := p.pay 0
  due := {}
  exits := p.pay_exits 0
  run := by
    intro rs s t k h
    simpa only [Usage.tick_zero,Usage.zero_seq] using p.pay_ok 0 rs s t k h

private def followed (p : Part a) (q : Part b) (guard : a.exits = true → q.due = {}) :
    Part (.seq a b) where
  code := .seq p.code q.code
  due := p.due.plus q.due
  exits := by simp [Block.exits,p.exits,q.exits]
  run := by
    intro rs s t k h
    let r := (a.code rs).run sem s k
    obtain ⟨first,c,d⟩ := p.run rs s t k h
    simp only [Block.code,Prog.run,Prog.thenRun,guardRunning_run,exec_seq,p.exits,first.final.halt]
    split
    · rename_i halt
      have rest := Paid.tick first.final 0
      rw [guard (Bool.and_eq_true_iff.mp halt).1]
      exact ⟨first.seq rest,c,d⟩
    · obtain ⟨next,c',d'⟩ := q.run rs _ _ (r.2.cells.remaining k) first.final
      exact ⟨first.seq next,c'.trans c,d'.trans d⟩

/-- A continuation following a possible break pays inside its guard. -/
private def seq (p : Part a) (q : Part b) : Part (.seq a b) :=
  if done : a.exits then p.followed q.flush (fun _ => rfl)
  else p.followed q (fun h => absurd h done)

private def branch (e : Expr) (p : Part a) (q : Part b) :
    Part (.branch (.cond e) a b) where
  code := .branch (.cond (rename e)) p.flush.code q.flush.code
  due := ⟨(Test.cond e).cost,0⟩
  exits := by simp [Block.exits,p.flush.exits,q.flush.exits]
  run := by
    intro rs s t k h
    let z := (Test.cond e).cost
    simp only [Block.code,Prog.run,Prog.thenRun,sem,Test.choose,exec_if,eval_rename,h.vars]
    split
    · obtain ⟨step,c,d⟩ := p.flush.run rs s t ((Usage.tick z).cells.remaining k) h
      exact ⟨(Paid.tick h z).seq step,c,d⟩
    · obtain ⟨step,c,d⟩ := q.flush.run rs s t ((Usage.tick z).cells.remaining k) h
      exact ⟨(Paid.tick h z).seq step,c,d⟩

/-- Only the active pair of reader tails must agree. The saved cursors
in the caller may be unrelated to the measured stream's cursors. -/
private abbrev Stack := List (List Word × List Word)

private def InLoop (left right : Stack) (s t : Frame) :=
  ∃ c, s.cursors = c :: left ∧ t.cursors = c :: right

private inductive Parallel : Scan → Scan → Prop where
  | each (key : String) : Parallel (.each 0 key) (.each 0 (slot key))
  | times (n : Nat) : Parallel (.times n) (.times n)

variable {l r : Scan} {left right : Stack}

private theorem Parallel.advance (w : Parallel l r) (h : Match s t)
    (pos : InLoop left right s t) :
    Paid {} s t (l.advance s,.zero) (r.advance t) ∧
      InLoop left right (l.advance s) (r.advance t) := by
  obtain ⟨⟨xs,ys⟩,c,d⟩ := pos
  cases w with
  | times n =>
    have unchanged (a : Frame) : (Scan.times n).advance a = a := by
      simp [Scan.advance]; split <;> rfl
    rw [unchanged,unchanged]
    exact ⟨Paid.tick h 0,_,c,d⟩
  | each key =>
    have next (a : Frame) (stack : Stack) (k : String) (cur : a.cursors = (xs,ys) :: stack) :
        (Scan.each 0 k).advance a =
          {a with cursors := (xs.tail,[]) :: stack}.write k (xs.headD 0) := by
      simp [Scan.advance,cur]
    rw [next _ _ _ c, next _ _ _ d]
    refine ⟨⟨⟨?_,h.out,h.halt⟩,?_,rfl,0,0,rfl,rfl,?_,?_⟩,_,rfl,rfl⟩
    · rw [Loan.Edit.frame_put,Loan.Edit.frame_put,fetch_put,env_mk,env_mk,h.vars]
      rfl
    · intro k _ _ ne
      simp [Frame.env_write,env_mk,ne]
    · simp [tracks,Frame.env_write,env_mk]
    · simp [tracks,Frame.env_write,env_mk]

private def visit (rs : Readers) (scan : Scan) (body : Block) : Code :=
  guardRunning body.exits (.seq (.prim (.step (.advance scan))) (body.code rs))

/-- Charge a visit only when the guard admits it. The visit that breaks
still contributes the advance tick and all of its executed instructions. -/
private theorem once (w : Parallel l r) (p : Part b) (rs : Readers)
    (s t : Frame) (k j : Nat) (h : Match s t) (pos : InLoop left right s t) :
    let x := (visit rs l b).run sem s k
    let y := ((visit rs r (p.pay 1)).run sem t j).1
    Paid {} s t x y ∧ InLoop left right x.1 y := by
  simp only [visit,guardRunning_run,pay_exits,h.halt]
  split
  · exact ⟨Paid.tick h 0,pos⟩
  · obtain ⟨moved,⟨z,c,d⟩⟩ := w.advance h pos
    obtain ⟨step,c',d'⟩ := p.pay_ok 1 rs _ _ ((Usage.tick 1).cells.remaining k) moved.final
    have paid := moved.seq step
    rw [Usage.zero_seq] at paid
    have fee : l.stepCost = 1 := by cases w <;> rfl
    simp only [Prog.run,Prog.thenRun,sem,Act.apply,Act.cost,fee]
    rw [exec_eq rs (p.pay 1)]
    exact ⟨paid,z,c'.trans c,d'.trans d⟩

private theorem iterate (w : Parallel l r) (p : Part b) (rs : Readers) (n : Nat)
    (s t : Frame) (k j : Nat) (h : Match s t) (pos : InLoop left right s t) :
    let x := Prog.iter ((visit rs l b).run sem) n s k
    let y := (Prog.iter ((visit rs r (p.pay 1)).run sem) n t j).1
    Paid {} s t x y ∧ InLoop left right x.1 y := by
  induction n generalizing s t k j with
  | zero => exact ⟨Paid.tick h 0,pos⟩
  | succ n ih =>
    obtain ⟨step,next⟩ := once w p rs s t k j h pos
    let a := (visit rs l b).run sem s k
    let z := (visit rs r (p.pay 1)).run sem t j
    obtain ⟨rest,final⟩ := ih _ _ (a.2.cells.remaining k) (z.2.cells.remaining j) step.final next
    exact ⟨step.seq rest, final⟩

private def scan {l r : Scan} (w : Parallel l r) (p : Part b) :
    Part (.scan l b) where
  code := .scan r (p.pay 1)
  due := ⟨1,0⟩
  exits := rfl
  run := by
    intro rs s t k h
    let a := {s with cursors := l.inputs rs :: s.cursors}
    let z := {t with cursors := r.inputs rs :: t.cursors}
    have same : r.inputs rs = l.inputs rs := by cases w <;> rfl
    have count : r.visits rs = l.visits rs := by cases w <;> rfl
    have start : InLoop s.cursors t.cursors a z :=
      ⟨_,rfl,congrArg (· :: t.cursors) same⟩
    obtain ⟨paid,tail,c,d⟩ := iterate w p rs (l.visits rs) a z
      ((Usage.tick 1).cells.remaining k) 0 ⟨h.vars,h.out,h.halt⟩ start
    obtain ⟨q,m,bill,len,i,j⟩ := paid.counts
    simp only [Block.code,exec,Prog.run,Prog.thenRun,sem,Act.apply,Act.cost,count]
    refine ⟨⟨⟨paid.final.vars,paid.final.out,rfl⟩,paid.kept,paid.mark,
      1+q,m,?_,len,?_,j⟩,congrArg List.tail c,congrArg List.tail d⟩
    · exact congrArg ((Usage.tick 1).seq)
        ((congrArg (·.seq .zero) bill).trans (Usage.seq_zero (Usage.valid_tick _))) |>.trans
          (Usage.tick_seq ..)
    · exact tracks_add (show tracks (t.env tally) (t.env tally) 1 1 from rfl) i

private def read? : (b : Block) → Option (Part b)
  | .skip => some silent
  | .step (.assign k e) => some (assign k e)
  | .step (.emit e) => some (emit e)
  | .step .stop => some stop
  | .seq a b => return seq (← read? a) (← read? b)
  | .branch (.cond e) a b => return branch e (← read? a) (← read? b)
  | .scan (.each 0 k) b => return scan (.each k) (← read? b)
  | .scan (.times n) b => return scan (.times n) (← read? b)
  | _ => none

end Part

/-- Instrument a pass without changing its emitted words. Supported loops
traverse the first reader or repeat a fixed number of times. The pass may
append, but cannot update pending words or use a checkpoint. -/
def instrument (b : Block) : Option Block :=
  (Part.read? b).map fun p => p.flush.code

theorem instrument_exits {b code : Block} (ok : instrument b = some code) :
    code.exits = b.exits := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact p.flush.exits

/-- Run from the same register values as the original provider. Work
includes every executed test, loop entry, visit, and early exit. -/
theorem instrument_exec (f : Func) {code : Block} (ok : instrument f.body = some code)
    (closed : f.body.exits = false) (xs args : List Word) (s : Frame)
    (empty : s.output = []) (live : s.stopped = false)
    (init : fetch s.env = (f.start [xs] args).env)
    (q : s.env tally = 0) (m : s.env width = 0) :
    let t := exec [xs] code s
    t.output.reverse = (f.run [xs] args).1 ∧
    t.env (slot "$result") = (f.run [xs] args).2 ∧
    t.env tally = BitVec.ofNat 32 (f.pass [xs] args).2.steps.peak ∧
    t.env width = BitVec.ofNat 32 (f.run [xs] args).1.length ∧
    t.stopped = false ∧ t.sink.mark = s.sink.mark ∧
    ∀ k, k ≠ tally → k ≠ width → (∀ j, k ≠ slot j) → t.env k = s.env k := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  have paid := (p.flush.run [xs] _ s 0 ⟨init,empty,live⟩).1
  obtain ⟨n,w,bill,len,work,words⟩ := paid.counts
  refine ⟨congrArg List.reverse paid.final.out, congrFun paid.final.vars "$result",?_,?_,
    paid.final.halt.trans (f.body.running_of_no_exit _ _ _ rfl closed),
    paid.mark, paid.kept⟩
  · rw [Func.pass,bill]
    simpa [tracks,q,Part.flush,Usage.tick,Demand.ofGate] using work
  · rw [Func.run,List.length_reverse,Func.pass,len]
    simpa [tracks,m,Part.flush,Func.start,Frame.start,Frame.output] using words

end Lorenz.Stream.Measured
