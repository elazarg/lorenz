import Lorenz.Loan.Measured.Stream

/-!
# Measure a speculative stream pass

The pass writes into the caller's pending segment. Its private registers
track the original stream's work and the width actually emitted. A block
can leave a constant pair of increments to its enclosing block. Sequences
combine these constants until control flow can skip an increment. For a
loop with no escaping break, scale its fixed increments by the visit
count. A fixed count folds into the enclosing block's fee.
A loop that can break pays for each visit on entry.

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

/-- Source bindings are renamed, so no instruction can overwrite this length. -/
private def Knows (rs : Readers) (t : Frame) :=
  t.env "len(input)" = BitVec.ofNat 32 (readAt rs 0).length

private theorem Knows.after {rs : Readers} {s t : Frame} (h : Knows rs s) (kept : Kept s t) :
    Knows rs t := by
  refine (kept "len(input)" (by decide) (by decide) ?_).trans h
  intro j same
  have eq := congrArg String.toList same
  simp [slot] at eq

private structure Match (s t : Frame) : Prop where
  vars : fetch t.env = s.env
  out : t.output = s.output
  halt : t.stopped = s.stopped

private structure Fee where
  work : Nat := 0
  words : Nat := 0

private def Fee.plus (x y : Fee) : Fee :=
  ⟨x.work + y.work, x.words + y.words⟩

private def Fee.times (d : Fee) (n : Nat) : Fee :=
  ⟨d.work * n, d.words * n⟩

private theorem Fee.succ (d : Fee) (n : Nat) :
    d.times (n+1) = d.plus (d.times n) := by
  simp [times,plus,Nat.mul_succ,Nat.add_comm]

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
  run : ∀ (rs : Readers) (s t : Frame) (k : Nat), Match s t → Knows rs t →
    let r := (b.code rs).run sem s k
    let u := exec rs code t
    Paid due s t r u ∧ r.1.cursors = s.cursors ∧ u.cursors = t.cursors

/-- Reader visits use the immutable length supplied at the owner boundary.
Fixed repetition and straight-line charges need no additional register. -/
private inductive Multiplier where
  | once
  | input

private def Multiplier.count (rs : Readers) : Multiplier → Nat
  | .once => 1
  | .input => (readAt rs 0).length

private def Multiplier.term (n : Nat) : Multiplier → Expr
  | .once => .lit (BitVec.ofNat 32 n)
  | .input => if n = 1 then .var "len(input)"
    else .bin .mul (.lit (BitVec.ofNat 32 n)) (.var "len(input)")

private theorem Multiplier.eval (x : Multiplier) {rs : Readers} (t : Frame) (n : Nat)
    (h : Knows rs t) :
    (x.term n).eval t.env = BitVec.ofNat 32 (n * x.count rs) := by
  cases x with
  | once => simp only [term,count,Nat.mul_one]; rfl
  | input =>
    unfold Knows at h
    rw [term,count]
    split
    · subst n
      rw [Nat.one_mul]; exact h
    · simp only [Expr.eval,Expr.run,Bin.eval,h,BitVec.ofNat_mul]

private def bump (key : String) (n : Nat) (x : Multiplier) : Block :=
  if n = 0 then .skip else .step (.assign key (.bin .add (.var key) (x.term n)))

private theorem bump_exits (key : String) (n : Nat) (x : Multiplier) :
    (bump key n x).exits = false := by
  unfold bump
  split <;> rfl

private theorem bump_ok (rs : Readers) (t : Frame) (key : String) (n : Nat) (x : Multiplier)
    (h : Knows rs t) :
    let u := exec rs (bump key n x) t
    u.env = put t.env key (t.env key + BitVec.ofNat 32 (n*x.count rs)) ∧ u.sink = t.sink ∧
      u.stopped = t.stopped ∧ u.cursors = t.cursors := by
  unfold bump
  split
  · subst n
    exact ⟨by funext k; simp [exec_skip,put]; rintro rfl; rfl,rfl,rfl,rfl⟩
  · rw [← x.eval t n h]
    exact ⟨Loan.Edit.frame_put t _ _,rfl,rfl,rfl⟩

private def charge (d : Fee) (x : Multiplier) : Block :=
  .seq (bump tally d.work x) (bump width d.words x)

private theorem charge_exits (d : Fee) (x : Multiplier) : (charge d x).exits = false := by
  simp [charge,Block.exits,bump_exits]

private theorem charge_ok (d : Fee) (x : Multiplier) (rs : Readers)
    (s t : Frame) (h : Match s t) (len : Knows rs t) :
    let w := exec rs (charge d x) t
    Match s w ∧ Kept t w ∧ w.sink = t.sink ∧ w.cursors = t.cursors ∧
    w.env tally = t.env tally + BitVec.ofNat 32 (d.work * x.count rs) ∧
    w.env width = t.env width + BitVec.ofNat 32 (d.words * x.count rs) := by
  let z := exec rs (bump tally d.work x) t
  let w := exec rs (bump width d.words x) z
  obtain ⟨a,o,l,c⟩ := bump_ok rs t tally d.work x len
  change z.env = _ at a
  have mid : Kept t z := by intro k ne _ _; simp [a,put,ne]
  obtain ⟨a',o',l',c'⟩ := bump_ok rs z width d.words x (len.after mid)
  change w.env = _ at a'
  have sink : w.sink = t.sink := o'.trans o
  simp only [charge,exec_seq,bump_exits,Bool.false_and,Bool.false_eq_true,ite_false]
  refine ⟨⟨?_,?_,(l'.trans l).trans h.halt⟩,?_,sink,c'.trans c,?_,?_⟩
  · rw [a',a,← h.vars]
    funext j
    simp [fetch,put]
  · rw [Frame.output,sink]; exact h.out
  · intro k nt nw _
    rw [a',a]; simp [put,nt,nw]
  · rw [a',a]; simp [put,show tally ≠ width by decide]
  · rw [a',a]; simp [put,show width ≠ tally by decide]

/-- Settle the prepaid part and carry the remaining fee outwards. -/
private theorem settle {a b c : Word} {d e v : Nat}
    (add : b = a + BitVec.ofNat 32 d) (h : tracks b c (d+e) v) : tracks a c e v := by
  unfold tracks at *
  rw [add,BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 32 d),← BitVec.add_assoc,
    BitVec.add_assoc a,BitVec.add_comm (BitVec.ofNat 32 d),← BitVec.add_assoc] at h
  exact (BitVec.add_left_inj _).mp h

namespace Part
variable {a b : Block}

private def fee (p : Part b) (extra : Nat) : Fee := Fee.plus ⟨extra,0⟩ p.due

private def pay (p : Part b) (extra : Nat) :=
  Block.seq (charge (p.fee extra) .once) p.code

private theorem pay_exits (p : Part b) (extra : Nat) :
    (p.pay extra).exits = b.exits := by simp [pay,Block.exits,charge_exits,p.exits]

/-- Pay before executing the body, since the selected arm can break.
Include any work done by the enclosing visit. -/
private theorem pay_ok (p : Part b) (extra : Nat) (rs : Readers)
    (s t : Frame) (k : Nat) (h : Match s t) (len : Knows rs t) :
    let r := (b.code rs).run sem s k
    let v := exec rs (p.pay extra) t
    Paid {} s t (r.1,(Usage.tick extra).seq r.2) v ∧
      r.1.cursors = s.cursors ∧ v.cursors = t.cursors := by
  obtain ⟨init,keep,sink,c,i,j⟩ := charge_ok (p.fee extra) .once rs s t h len
  obtain ⟨paid,c1,c2⟩ := p.run rs _ _ k init (len.after keep)
  obtain ⟨q,m,used,size,work,words⟩ := ((Paid.tick init extra).seq paid).counts
  simp only [Multiplier.count,Nat.mul_one] at i j
  simp only [pay,exec_seq,charge_exits,Bool.false_and,Bool.false_eq_true,ite_false]
  refine ⟨⟨paid.final,?_,paid.mark.trans (congrArg Sink.mark sink),
    q,m,used,size,settle i work,settle j words⟩,c1,c2.trans c⟩
  intro key nt nw ne
  exact (paid.kept key nt nw ne).trans (keep key nt nw ne)

private def silent : Part .skip :=
  ⟨.skip,{},rfl,fun _ _ _ _ h _ => ⟨Paid.tick h 0,rfl,rfl⟩⟩

private def assign (key : String) (e : Expr) : Part (.step (.assign key e)) := by
  refine ⟨.step (.assign (slot key) (rename e)),⟨e.cost+1,0⟩,rfl,?_⟩
  intro rs s t k h _
  simp only [Block.code,Prog.run,sem,exec_step,Act.apply,eval_rename,h.vars]
  refine ⟨⟨⟨?_,h.out,h.halt⟩,?_,rfl,e.cost+1,0,rfl,rfl,?_,?_⟩,rfl,rfl⟩
  · rw [Loan.Edit.frame_put,Loan.Edit.frame_put,fetch_put,h.vars]
  · intro x _ _ ne
    simp [Frame.env_write,ne]
  · simp [tracks,Frame.env_write]
  · simp [tracks,Frame.env_write]

private def emit (e : Expr) : Part (.step (.emit e)) := by
  refine ⟨.step (.emit (rename e)),⟨e.cost+1,1⟩,rfl,?_⟩
  intro rs s t k h _
  simp only [Block.code,Prog.run,sem,exec_step,Act.apply,eval_rename,h.vars]
  refine ⟨⟨⟨h.vars,?_,h.halt⟩,fun _ _ _ _ => rfl,rfl,e.cost+1,1,rfl,?_,rfl,rfl⟩,trivial,trivial⟩
  · simp only [output_push,h.out]
  · simp only [output_push,List.length_cons]

private def stop : Part (.step .stop) :=
  ⟨.step .stop,⟨1,0⟩,rfl,fun _ _ _ _ h _ =>
    ⟨⟨⟨h.vars,h.out,rfl⟩,fun _ _ _ _ => rfl,rfl,1,0,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

private def flush (p : Part a) : Part a where
  code := p.pay 0
  due := {}
  exits := p.pay_exits 0
  run := by
    intro rs s t k h len
    simpa only [Usage.tick_zero,Usage.zero_seq] using p.pay_ok 0 rs s t k h len

private def followed (p : Part a) (q : Part b) (guard : a.exits = true → q.due = {}) :
    Part (.seq a b) where
  code := .seq p.code q.code
  due := p.due.plus q.due
  exits := by simp [Block.exits,p.exits,q.exits]
  run := by
    intro rs s t k h len
    let r := (a.code rs).run sem s k
    obtain ⟨first,c,d⟩ := p.run rs s t k h len
    simp only [Block.code,Prog.run,Prog.thenRun,guardRunning_run,exec_seq,p.exits,first.final.halt]
    split
    · rename_i halt
      have rest := Paid.tick first.final 0
      rw [guard (Bool.and_eq_true_iff.mp halt).1]
      exact ⟨first.seq rest,c,d⟩
    · obtain ⟨next,c',d'⟩ := q.run rs _ _ (r.2.cells.remaining k) first.final (len.after first.kept)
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
    intro rs s t k h len
    let z := (Test.cond e).cost
    simp only [Block.code,Prog.run,Prog.thenRun,sem,Test.choose,exec_if,eval_rename,h.vars]
    split
    · obtain ⟨step,c,d⟩ := p.flush.run rs s t ((Usage.tick z).cells.remaining k) h len
      exact ⟨(Paid.tick h z).seq step,c,d⟩
    · obtain ⟨step,c,d⟩ := q.flush.run rs s t ((Usage.tick z).cells.remaining k) h len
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

/-- A breaking visit pays in its own guard. Otherwise the entire fixed
part, including the advance, can be paid at scan entry. -/
private def visitBody (p : Part b) (lift : Bool) : Block := if b.exits || !lift then p.pay 1 else p.code

private def fixed (p : Part b) (lift : Bool) : Fee :=
  if b.exits || !lift then {} else p.fee 1

private theorem visit_exits (p : Part b) (lift : Bool) : (p.visitBody lift).exits = b.exits := by
  unfold visitBody
  split
  · exact p.pay_exits _
  · exact p.exits

private theorem entered (p : Part b) (lift : Bool) (rs : Readers) (s t : Frame) (k : Nat)
    (h : Match s t) (len : Knows rs t) :
    let r := (b.code rs).run sem s k
    let v := exec rs (p.visitBody lift) t
    Paid (p.fixed lift) s t (r.1,(Usage.tick 1).seq r.2) v ∧
      r.1.cursors = s.cursors ∧ v.cursors = t.cursors := by
  unfold visitBody fixed
  split
  · exact p.pay_ok 1 rs s t k h len
  · obtain ⟨step,c,d⟩ := p.run rs s t k h len
    exact ⟨(Paid.tick h 1).seq step,c,d⟩

private theorem once (lift : Bool) (w : Parallel l r) (p : Part b) (rs : Readers)
    (s t : Frame) (k j : Nat) (h : Match s t) (pos : InLoop left right s t)
    (len : Knows rs t) :
    let x := (visit rs l b).run sem s k
    let y := ((visit rs r (p.visitBody lift)).run sem t j).1
    Paid (p.fixed lift) s t x y ∧ InLoop left right x.1 y := by
  simp only [visit,guardRunning_run,visit_exits,h.halt]
  split
  · rename_i halt
    rw [fixed,(Bool.and_eq_true_iff.mp halt).1,Bool.true_or,ite_eq_left rfl]
    exact ⟨Paid.tick h 0,pos⟩
  · obtain ⟨moved,⟨z,c,d⟩⟩ := w.advance h pos
    obtain ⟨step,c',d'⟩ := p.entered lift rs _ _ ((Usage.tick 1).cells.remaining k)
      moved.final (len.after moved.kept)
    have paid := moved.seq step
    simp only [Usage.zero_seq,Fee.plus,Nat.zero_add] at paid
    have fee : l.stepCost = 1 := by cases w <;> rfl
    simp only [Prog.run,Prog.thenRun,sem,Act.apply,Act.cost,fee]
    rw [exec_eq rs (p.visitBody lift)]
    exact ⟨paid,z,c'.trans c,d'.trans d⟩

private theorem iterate (lift : Bool) (w : Parallel l r) (p : Part b) (rs : Readers) (n : Nat)
    (s t : Frame) (k j : Nat) (h : Match s t) (pos : InLoop left right s t)
    (len : Knows rs t) :
    let x := Prog.iter ((visit rs l b).run sem) n s k
    let y := (Prog.iter ((visit rs r (p.visitBody lift)).run sem) n t j).1
    Paid ((p.fixed lift).times n) s t x y ∧ InLoop left right x.1 y := by
  induction n generalizing s t k j with
  | zero => exact ⟨Paid.tick h 0,pos⟩
  | succ n ih =>
    obtain ⟨step,next⟩ := once lift w p rs s t k j h pos len
    let a := (visit rs l b).run sem s k
    let z := (visit rs r (p.visitBody lift)).run sem t j
    obtain ⟨rest,final⟩ := ih _ _ (a.2.cells.remaining k) (z.2.cells.remaining j)
      step.final next (len.after step.kept)
    rw [Fee.succ]
    exact ⟨step.seq rest, final⟩

/-- Pay the reader-dependent part here. Constant fees can pass out of
a fixed loop, even into another enclosing loop's fixed part. -/
private def dynamic (d : Fee) : Scan → Fee
  | .each 0 _ => d
  | _ => {}

private def deferred (d : Fee) : Scan → Fee
  | .times n => d.times n
  | _ => {}

private theorem split_fee (w : Parallel l r) (d : Fee) (rs : Readers) :
    d.times (l.visits rs) =
      ((dynamic d l).times (Multiplier.count rs .input)).plus (deferred d l) := by
  cases w <;> simp [dynamic,deferred,Multiplier.count,Scan.visits,Fee.times,Fee.plus]

private def scan (lift : Bool) {l r : Scan} (w : Parallel l r) (p : Part b) :
    Part (.scan l b) where
  code := .seq (charge (dynamic (p.fixed lift) l) .input) (.scan r (p.visitBody lift))
  due := Fee.plus ⟨1,0⟩ (deferred (p.fixed lift) l)
  exits := by simp [Block.exits,charge_exits]
  run := by
    intro rs s t k h len
    let u := exec rs (charge (dynamic (p.fixed lift) l) .input) t
    obtain ⟨init,keep,sink,cur,work,words⟩ := charge_ok (dynamic (p.fixed lift) l) .input rs s t h len
    let a := {s with cursors := l.inputs rs :: s.cursors}
    let z := {u with cursors := r.inputs rs :: u.cursors}
    have same : r.inputs rs = l.inputs rs := by cases w <;> rfl
    have count : r.visits rs = l.visits rs := by cases w <;> rfl
    have start : InLoop s.cursors u.cursors a z :=
      ⟨_,rfl,congrArg (· :: u.cursors) same⟩
    obtain ⟨paid,tail,c,d⟩ := iterate lift w p rs (l.visits rs) a z
      ((Usage.tick 1).cells.remaining k) 0 ⟨init.vars,init.out,init.halt⟩ start (len.after keep)
    rw [split_fee w] at paid
    obtain ⟨q,m,bill,size,i,j⟩ := paid.counts
    simp only [exec_seq,charge_exits,Bool.false_and,Bool.false_eq_true,ite_false]
    simp only [Block.code,exec,Prog.run,Prog.thenRun,sem,Act.apply,Act.cost,count]
    simp only [Fee.plus,Nat.zero_add]
    refine ⟨⟨⟨paid.final.vars,paid.final.out,rfl⟩,?_,paid.mark.trans (congrArg Sink.mark sink),
      1+q,m,?_,size,?_,settle words j⟩,congrArg List.tail c,
      (congrArg List.tail d).trans cur⟩
    · intro key nt nw ne
      exact (paid.kept key nt nw ne).trans (keep key nt nw ne)
    · exact congrArg ((Usage.tick 1).seq)
        ((congrArg (·.seq .zero) bill).trans (Usage.seq_zero (Usage.valid_tick _))) |>.trans
          (Usage.tick_seq ..)
    · exact tracks_add (show tracks (t.env tally) (t.env tally) 1 1 from rfl)
        (settle work i)

private def read? (lift : Bool) : (b : Block) → Option (Part b)
  | .skip => some silent
  | .step (.assign k e) => some (assign k e)
  | .step (.emit e) => some (emit e)
  | .step .stop => some stop
  | .seq a b => return seq (← read? lift a) (← read? lift b)
  | .branch (.cond e) a b => return branch e (← read? lift a) (← read? lift b)
  | .scan (.each 0 k) b => return scan lift (.each k) (← read? lift b)
  | .scan (.times n) b => return scan lift (.times n) (← read? lift b)
  | _ => none

end Part

/-- Instrument a pass without changing its emitted words. Supported loops
traverse the first reader or repeat a fixed number of times. Closed reader
loops use the caller's `len(input)` register. The pass may append, but
cannot update pending words or use a checkpoint. -/
def instrument (b : Block) (lift : Bool := true) : Option Block :=
  (Part.read? lift b).map fun p => p.flush.code

theorem instrument_exits {b code : Block} {lift : Bool} (ok : instrument b lift = some code) :
    code.exits = b.exits := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact p.flush.exits

/-- Run from the same register values as the original provider. Work
includes every executed test, loop entry, visit, and early exit. -/
theorem instrument_exec (f : Func) {code : Block} {lift : Bool} (ok : instrument f.body lift = some code)
    (closed : f.body.exits = false) (xs args : List Word) (s : Frame)
    (empty : s.output = []) (live : s.stopped = false)
    (init : fetch s.env = (f.start [xs] args).env)
    (q : s.env tally = 0) (m : s.env width = 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length) :
    let t := exec [xs] code s
    t.output.reverse = (f.run [xs] args).1 ∧
    t.env (slot "$result") = (f.run [xs] args).2 ∧
    t.env tally = BitVec.ofNat 32 (f.pass [xs] args).2.steps.peak ∧
    t.env width = BitVec.ofNat 32 (f.run [xs] args).1.length ∧
    t.stopped = false ∧ t.sink.mark = s.sink.mark ∧
    ∀ k, k ≠ tally → k ≠ width → (∀ j, k ≠ slot j) → t.env k = s.env k := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  have paid := (p.flush.run [xs] _ s 0 ⟨init,empty,live⟩ input).1
  obtain ⟨n,w,bill,len,work,words⟩ := paid.counts
  refine ⟨congrArg List.reverse paid.final.out, congrFun paid.final.vars "$result",?_,?_,
    paid.final.halt.trans (f.body.running_of_no_exit _ _ _ rfl closed),
    paid.mark, paid.kept⟩
  · rw [Func.pass,bill]
    simpa [tracks,q,Part.flush,Usage.tick,Demand.ofGate] using work
  · rw [Func.run,List.length_reverse,Func.pass,len]
    simpa [tracks,m,Part.flush,Func.start,Frame.start,Frame.output] using words

end Lorenz.Stream.Measured
