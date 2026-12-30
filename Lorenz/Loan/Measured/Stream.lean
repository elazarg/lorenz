import Lorenz.Loan.Measured.Source
import Lorenz.Loan.Measured.Names
import Lorenz.Stream.Until

/-!
# Execute and measure a mutable loan in a stream

The stream reads the old buffer once, then visits the literal suffix in
order. It can emit the transformed words or compute only the final registers
and work. The work register counts source loan steps modulo 2^32.
-/
namespace Lorenz.Loan.Measured
open Scalar Stream.Fold

mutual
private def rename : Expr → Expr
  | .lit w => .lit w
  | .var k => .var (slot k)
  | .unary op x => .unary op (rename x)
  | .bin op x y => .bin op (rename x) (rename y)
  | .select t x y => .select (rename t) (rename x) (rename y)
  | .call h xs => .call h (renameArgs xs)

private def renameArgs : Args → Args
  | .nil => .nil
  | .cons x xs => .cons (rename x) (renameArgs xs)
end

mutual
private theorem run_rename (v : Env) (e : Expr) : (rename e).run v = e.run (fetch v) := by
  cases e with
  | lit | var => rfl
  | unary op x => simp only [rename, Expr.run, run_rename v x]
  | bin op x y => simp only [rename, Expr.run, run_rename v x, run_rename v y]
  | select t x y => simp only [rename, Expr.run, run_rename v t, run_rename v x, run_rename v y]
  | call h xs => simp only [rename, Expr.run, args_rename v xs]

private theorem args_rename (v : Env) (xs : Args) : (renameArgs xs).run v = xs.run (fetch v) := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [renameArgs, Args.run, run_rename v x, args_rename v xs]
end

private theorem eval_rename (v : Env) (e : Expr) :
    (rename e).eval v = e.eval (fetch v) :=
  congrArg Prod.fst (run_rename v e)

/-- Collect the fixed part of straight-line work into a single update.
Each arm adds its own work only when taken. -/
private def pay (q : Edit × Nat) (extra : Nat) : Edit :=
  if q.2 + extra = 0 then q.1 else
    .seq q.1 (.assign tally (.bin .add (.var tally) (.lit (BitVec.ofNat 32 (q.2 + extra)))))

private def priced : Edit → Edit × Nat
  | .skip => (.skip,0)
  | .assign k x => (.assign (slot k) (rename x), x.cost + 1)
  | .seq a b =>
    let x := priced a
    let y := priced b
    (.seq x.1 y.1, x.2 + y.2)
  | .branch t a b =>
    (.branch (rename t) (pay (priced a) 0) (pay (priced b) 0), WordCode.guardCost t t.cost)

private def Kept (v w : Env) : Prop :=
  ∀ k, k ≠ tally → (∀ j, k ≠ slot j) → w k = v k

private theorem Kept.trans {v w u : Env} (h : Kept v w) (i : Kept w u) : Kept v u :=
  fun k a b => (i k a b).trans (h k a b)

private def Accurate (e : Edit) (q : Edit × Nat) : Prop :=
  ∀ v : Env, let w := q.1.apply v
    fetch w = e.apply (fetch v) ∧
    w tally + BitVec.ofNat 32 q.2 = v tally + BitVec.ofNat 32 (e.costAt (fetch v)) ∧
    Kept v w

private theorem paid {e : Edit} {q : Edit × Nat} (h : Accurate e q) (n : Nat) (v : Env) :
    let w := (pay q n).apply v
    fetch w = e.apply (fetch v) ∧
      w tally = v tally + BitVec.ofNat 32 (e.costAt (fetch v) + n) ∧ Kept v w := by
  obtain ⟨vars,bill,kept⟩ := h v
  unfold pay
  split
  · rename_i zero
    obtain ⟨left,right⟩ := Nat.add_eq_zero_iff.mp zero
    exact ⟨vars,by simpa [left,right] using bill,kept⟩
  · let w := q.1.apply v
    let k := w tally + BitVec.ofNat 32 (q.2 + n)
    change fetch (put w tally k) = _ ∧ put w tally k tally = _ ∧ Kept v (put w tally k)
    refine ⟨(fetch_tally ..).trans vars, ?_, kept.trans ?_⟩
    · simp only [put,ite_true,k,w,BitVec.ofNat_add,← BitVec.add_assoc,bill]
    · intro key ne _
      simp [put,ne,w]

private theorem accurate (e : Edit) : Accurate e (priced e) := by
  induction e with
  | skip => exact fun _ => ⟨rfl,rfl,fun _ _ _ => rfl⟩
  | assign k x =>
    intro v
    simp only [priced, Edit.apply, Edit.costAt, eval_rename, fetch_put]
    refine ⟨trivial,by simp [put],?_⟩
    intro key _ ne
    simp [put,ne]
  | seq a b ha hb =>
    intro v
    obtain ⟨va,ca,ka⟩ := ha v
    obtain ⟨vb,cb,kb⟩ := hb ((priced a).1.apply v)
    simp only [priced, Edit.apply, Edit.costAt]
    refine ⟨vb.trans (congrArg b.apply va),?_,ka.trans kb⟩
    rw [BitVec.ofNat_add,BitVec.add_comm _ (BitVec.ofNat 32 (priced b).2),
      ← BitVec.add_assoc,cb,va,BitVec.add_assoc,BitVec.add_comm _ (BitVec.ofNat 32 (priced a).2),
      ← BitVec.add_assoc,ca,BitVec.add_assoc,BitVec.ofNat_add]
  | branch t a b ha hb =>
    intro v
    simp only [priced, Edit.apply, Edit.costAt, eval_rename]
    split
    · obtain ⟨vars,cost,kept⟩ := paid ha 0 v
      exact ⟨vars,by rw [cost,Nat.add_zero,BitVec.ofNat_add]; ac_rfl,kept⟩
    · obtain ⟨vars,cost,kept⟩ := paid hb 0 v
      exact ⟨vars,by rw [cost,Nat.add_zero,BitVec.ofNat_add]; ac_rfl,kept⟩

/-- Charge the loop setup even for an empty reader. The fixed part of
the prelude can be placed directly in the initial counter literal. -/
private def preludeCode (e : Edit) : Edit :=
  let q := priced e
  .seq (.assign tally (.lit (BitVec.ofNat 32 (q.2 + 1)))) q.1

private theorem preludeCode_ok (e : Edit) (v : Env) :
    let w := (preludeCode e).apply v
    fetch w = e.apply (fetch v) ∧
      w tally = BitVec.ofNat 32 (e.costAt (fetch v) + 1) ∧ Kept v w := by
  let w := put v tally (BitVec.ofNat 32 ((priced e).2 + 1))
  obtain ⟨vars,cost,kept⟩ := accurate e w
  have vars' : fetch w = fetch v := fetch_tally ..
  have count : w tally = BitVec.ofNat 32 ((priced e).2 + 1) := by simp [w,put]
  rw [vars'] at vars cost
  refine ⟨vars,?_,Kept.trans ?_ kept⟩
  · let n := BitVec.ofNat 32 (priced e).2
    let c := BitVec.ofNat 32 (e.costAt (fetch v) + 1)
    have eq : (priced e).1.apply w tally + n = c + n := by
      rw [cost,count]
      simp only [c,n,BitVec.ofNat_add]
      ac_rfl
    change (priced e).1.apply w tally = c
    simpa only [BitVec.add_sub_cancel] using congrArg (· - n) eq
  · intro k ne _
    simp [w,put,ne]

private def visit (e : Edit) (key : String) (send : Bool) : Stream.Block :=
  .seq e.stream (if send then .step (.emit (.var key)) else .skip)

private def suffix (e : Edit) (key : String) (send : Bool) : List Word → Stream.Block
  | [] => .skip
  | x::xs => .seq (.step (.assign key (.lit x))) (.seq (visit e key send) (suffix e key send xs))

variable {f : Func} (p : Measured f)

/-- Run the same visit over reader zero and any appended constants.
The final binder is the value the original loan writes back. -/
def stream (tail : List Word) (send : Bool) : Stream.Block :=
  let e := pay (priced p.edit) 1
  let key := slot p.key
  .seq (preludeCode p.pre).stream
    (.seq (.scan (.each 0 key) (visit e key send)) (suffix e key send tail))

private theorem visit_exits (e key send) : (visit e key send).exits = false := by
  cases send <;> simp [visit,Stream.Block.exits,Edit.noBreak]

theorem stream_exits (tail : List Word) (send : Bool) : (p.stream tail send).exits = false := by
  have done (e key) : (suffix e key send tail).exits = false := by
    induction tail <;> simp_all [suffix,Stream.Block.exits,visit_exits]
  simp [stream,Stream.Block.exits,Edit.noBreak,done]

theorem stream_appends (tail : List Word) (send : Bool) : (p.stream tail send).appends = true := by
  have one (e key) : (visit e key send).appends = true := by
    cases send <;> simp [visit,Stream.Block.appends,Edit.appends]
  have done (e key) : (suffix e key send tail).appends = true := by
    induction tail <;> simp_all [suffix,Stream.Block.appends]
  simp [stream,Stream.Block.appends,Edit.appends,one,done]

private def collect (e : Edit) (key : String) (send : Bool) (s : Env × List Word) (x : Word) :
    Env × List Word :=
  let w := e.apply (put s.1 key x)
  (w, if send then w key :: s.2 else s.2)

private theorem transition (rs : Stream.Readers) (e key send) :
    Implements rs key (visit e key send) Prod.mk (collect e key send) := by
  intro f x k
  obtain ⟨v,o,c⟩ := e.stream_apply rs (f.write key x) k
  rw [Edit.frame_put] at v
  cases send <;>
    simp only [visit, Stream.Block.code, Edit.noBreak, Stream.guardRunning, Bool.false_eq_true,
      ite_false, ite_true, Prog.run, Prog.thenRun, Stream.sem, Stream.Act.apply, observe,
      output_push, env_mk, v,o,c,output_write,cursors_write,collect] <;> constructor <;> first | rfl | trivial

private theorem suffix_run (rs : Stream.Readers) (e key send) (tail : List Word) (s : Stream.Frame) :
    observe Prod.mk (exec rs (suffix e key send tail) s) =
      tail.foldl (collect e key send) (observe Prod.mk s) := by
  induction tail generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [suffix, exec_seq, Stream.Block.exits, visit_exits, Bool.false_and,
      Bool.false_eq_true, ite_false, exec_step, Stream.Act.apply, List.foldl_cons]
    rw [ih]
    exact congrArg (xs.foldl (collect e key send)) (transition rs e key send s x 0).1

private theorem stream_fold (tail : List Word) (send : Bool) (xs : List Word) (s : Stream.Frame) :
    observe Prod.mk (exec [xs] (p.stream tail send) s) =
      (xs ++ tail).foldl (collect (pay (priced p.edit) 1) (slot p.key) send)
        ((preludeCode p.pre).apply s.env,s.output) := by
  let t := exec [xs] (preludeCode p.pre).stream s
  let e := pay (priced p.edit) 1
  let k := slot p.key
  have scan := scanned (transition [xs] e k send) (visit_exits ..) 0 t 0
  have first : observe Prod.mk t = ((preludeCode p.pre).apply s.env,s.output) :=
    Prod.ext ((preludeCode p.pre).stream_apply [xs] s 0).1
      ((preludeCode p.pre).stream_apply [xs] s 0).2.1
  rw [first] at scan
  simp only [stream,exec_seq,Edit.noBreak,Stream.Block.exits,Bool.false_and,
    Bool.false_eq_true,ite_false,suffix_run,List.foldl_append]
  exact congrArg (tail.foldl (collect e k send)) scan

private theorem collect_correct (e : Edit) (key : String) (send : Bool) (xs : List Word)
    (v : Env) (out : List Word) (n : Nat) (count : v tally = BitVec.ofNat 32 n) :
    let r := xs.foldl (collect (pay (priced e) 1) (slot key) send) (v,out)
    let s := xs.foldl (e.accumulate key) (fetch v,n)
    fetch r.1 = s.1 ∧ r.1 tally = BitVec.ofNat 32 s.2 ∧
      r.2.reverse = out.reverse ++ (if send then Each.scan (e.step key) (fetch v) xs else []) ∧
      Kept v r.1 := by
  induction xs generalizing v out n with
  | nil => exact ⟨rfl,count,by simp [Each.scan],fun _ _ _ => rfl⟩
  | cons x xs ih =>
    let t := e.stepAt key (fetch v) x
    let w := (pay (priced e) 1).apply (put v (slot key) x)
    let words := if send then w (slot key) :: out else out
    obtain ⟨vars,bill,kept⟩ := paid (accurate e) 1 (put v (slot key) x)
    rw [fetch_put] at vars bill
    have state : fetch w = t.1 := vars
    have charge : w tally = BitVec.ofNat 32 (n + t.2) := by
      rw [show w tally = _ from bill]
      simp [put,count,t,Edit.stepAt,Nat.add_comm,BitVec.ofNat_add]
    have same : Kept v w := Kept.trans (by intro k _ ne; simp [put,ne]) kept
    obtain ⟨vars',cost',out',kept'⟩ := ih w words (n + t.2) charge
    rw [state] at vars' cost' out'
    refine ⟨vars',cost',?_,same.trans kept'⟩
    have item : w (slot key) = t.1 key := congrFun state key
    refine out'.trans ?_
    cases send <;> simp [words,item,t,Edit.stepAt,Edit.step,Edit.stepBy,Each.scan,Expr.eval,Expr.run]

/-- An arbitrary caller frame can supply the initial registers. The
counter is overwritten on entry, and all unrelated names retain their
values. Existing sink contents precede the transformed output. -/
theorem stream_exec (tail : List Word) (send : Bool) (xs args : List Word) (s : Stream.Frame)
    (init : fetch s.env = (f.initial (xs ++ tail) [] args).env) :
    let t := exec [xs] (p.stream tail send) s
    fetch t.env = (p.summary (xs ++ tail) args).1 ∧
    t.env tally = BitVec.ofNat 32 (p.summary (xs ++ tail) args).2 ∧
    t.output.reverse = s.output.reverse ++ (if send then p.output (xs ++ tail) args else []) ∧
    (∀ k, k ≠ tally → (∀ j, k ≠ slot j) → t.env k = s.env k) := by
  have folded := p.stream_fold tail send xs s
  obtain ⟨vars,cost,kept⟩ := preludeCode_ok p.pre s.env
  rw [init] at vars cost
  have facts := collect_correct p.edit p.key send (xs ++ tail) _ s.output _ cost
  rw [← folded,vars] at facts
  exact ⟨facts.1,facts.2.1,facts.2.2.1,kept.trans facts.2.2.2⟩

end Lorenz.Loan.Measured
