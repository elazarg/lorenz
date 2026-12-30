import Proofs.AllowanceRowsSource
import Proofs.AllowanceRowsScan
import Proofs.AllowanceModel

/-!
# Grouping whole payment records

Each visit validates one amount against the remaining control. The
inner scan supplies a total only at the first occurrence of a payee.
The outer scan emits exactly one triple there, reserving its last word
for the lookup. A bad payment stops the scan and voids the whole offer.
-/
namespace Lorenz.Library.Allowance.Records
open Lorenz.Stream Lorenz.Stream.Fold Scalar Payout.Batch

namespace Group

private def keys := ["p.payee","p.amount"]

private def visit : Block :=
  let bad := Expr.bin .bor (.bin .eq (.var "p.amount") (.lit 0))
    (.bin .gt (.var "p.amount") (.var "left"))
  let stop := Block.seq (.seq .skip (.step (.assign "valid" (.lit 0)))) (.step .stop)
  let check := Block.seq .skip (.branch (.cond bad) stop .skip)
  let debit := Block.step (.assign "left" (.bin .sub (.var "left") (.var "p.amount")))
  let init := ((check.seq debit).seq (.step (.assign "first" (.lit 1)))).seq
    (.step (.assign "total" (.lit 0)))
  let row := Block.seq (.seq (.seq .skip (.step (.emit (.var "p.payee"))))
    (.step (.emit (.var "total")))) (.step (.emit (.lit 0)))
  .seq (.seq init inner) (.branch (.cond (.var "first")) (.seq .skip row) .skip)

private def scan := Rows.scan 15 0 keys (some "i") visit

private def pay : Block :=
  let init := Block.seq (.seq .skip (.step (.assign "left" (.var "control"))))
    (.step (.assign "valid" (.lit 1)))
  .seq (.seq init scan) (.step (.assign "$result"
    (.bin .band (.var "valid") (.bin .eq (.var "left") (.lit 0)))))

private theorem body : producerBody = Rows.protect ["batch"] [(0,keys)] pay := by kernel_rfl

private def prep (f : Frame) :=
  ((f.write "left" (f.env "left" - f.env "p.amount")).write "first" 1).write "total" 0

private def emit (t : Frame) :=
  if t.env "first" != 0 then
    {t with sink := ((t.sink.push (t.env "p.payee")).push (t.env "total")).push 0}
  else t

open scoped Fold.Steps in
private theorem visit_exec (batch : List Word) (f : Frame) (live : f.stopped = false) :
    exec [batch] visit f =
      if f.env "p.amount" ≠ 0 ∧ f.env "p.amount" ≤ f.env "left" then
        emit (exec [batch] inner (prep f))
      else {(f.write "valid" 0) with stopped := true} := by
  have done (s : Frame) : (exec [batch] inner s).stopped = false := rfl
  have no : inner.exits = false := rfl
  by_cases zero : f.env "p.amount" = 0#32
  · simp [visit,zero,flag,live]
  by_cases over : f.env "left" < f.env "p.amount"
  · simp [visit,zero,flag,live,over,BitVec.not_le.mpr over]
  · unfold prep at *
    simp [visit,zero,flag,live,over,BitVec.not_lt.mp over,no,done,emit]

private structure State where
  left : Word
  valid : Word
  out : List Word

private def Holds (e : Env) (s : Sink) (a : State) : Prop :=
  e "left" = a.left ∧ e "valid" = a.valid ∧ s.data = a.out

private def step (batch : List Word) (a : State) (j : Nat) (row : Word × Word) : State × Bool :=
  let (key,x) := row
  if x ≠ 0 ∧ x ≤ a.left then
    let out := if firstAt key (pos j) 0 batch then 0 :: amount key batch :: key :: a.out else a.out
    (⟨a.left - x,a.valid,out⟩,false)
  else ({a with valid := 0},true)

private def settle (a : State) : Option (List Word) :=
  if (a.valid &&& flag (a.left == 0)) != 0 then some a.out.reverse else none

private theorem outer (batch : List Word) {xs : List (Word × Word)}
    (fit : batch.length < 2^32) (packed : batch = xs.flatMap fields) :
    ImplementsRows [batch] keys (some "i") visit fields Holds (step batch) := by
  rintro f a j ⟨key,x⟩ inside live ⟨left,valid,out⟩
  let p := bindRow (some "i") j f keys (fields (key,x))
  have l : p.env "left" = a.left := by simp [p,bindRow,keys,fields,Frame.env_write,left]
  have u : p.env "p.amount" = x := by simp [p,bindRow,keys,fields,Frame.env_write]
  have v : p.env "valid" = a.valid := by simp [p,bindRow,keys,fields,Frame.env_write,valid]
  have run : p.stopped = false := live
  rw [visit_exec batch p run,u,l,inner]
  simp only [step]
  split
  · obtain ⟨first,total,sink,cursors,done,keep⟩ :=
      inner_scanAt 14 (by decide +kernel) batch (prep p) j fit packed inside
        (by simp [prep,p,bindRow,keys,fields,Frame.env_write]) live
        (by simp [prep,Frame.env_write]) rfl
    have read : (prep p).env "p.payee" = key := by simp [prep,p,bindRow,keys,fields,Frame.env_write]
    rw [read] at first total
    have key' := (keep "p.payee" (by decide)).trans read
    have debit := (keep "left" (by decide)).trans (show (prep p).env "left" = a.left - x by
      simp [prep,Frame.env_write,l,u])
    have saved := (keep "valid" (by decide)).trans (show (prep p).env "valid" = a.valid by
      simp [prep,Frame.env_write,v])
    have words : (prep p).sink.data = a.out := out
    cases own : firstAt key (pos j) 0#32 batch
    · simp [Holds,emit,first,own,flag,debit,saved,sink,words,cursors,done]
      rfl
    · have sum := total (by simp [first,own,flag])
      simp [Holds,emit,first,own,flag,env_mk,key',sum,debit,saved,sink,words,cursors,done]
      rfl
  · simp [Holds,Frame.env_write,env_mk,l,sink_write,cursors_write]
    exact ⟨out,rfl⟩

/-- Only positions reached in this fold need a second word. -/
private theorem pairs (batch : List Word) (xs : List (Word × Word)) (j : Nat) (left : Word)
    (out : List Word) (room : (j + xs.length)*2 < 2^32) :
    settle (foldRows (step batch) j ⟨left,1,out⟩ xs) =
      (groupFrom batch (pos j) left (xs.flatMap fields)).map (out.reverse ++ ·) := by
  induction xs generalizing j left out with
  | nil =>
    by_cases zero : left = 0#32 <;> simp [foldRows,settle,groupFrom,flag,zero]
  | cons row xs ih =>
    obtain ⟨key,x⟩ := row
    rw [List.length_cons] at room
    have next : pos (j+1) = pos j + 1 + 1 := by
      unfold pos
      rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
      simp [BitVec.ofNat_add_ofNat, Nat.succ_mul, Nat.add_assoc]
    simp only [foldRows,step,List.flatMap_cons,fields,List.cons_append,List.nil_append,groupFrom]
    split
    · simp only [Bool.false_eq_true,ite_false]
      rw [ih (j+1) (left-x) _ (by omega),next]
      cases firstAt key (pos j) 0 batch <;> simp [Function.comp_def]
    · simp [settle,flag]

/-- The shape guard rejects the same dangling word as the original model. -/
theorem shape (batch xs : List Word) :
    if xs.length % 2 = 0 then ∃ ps : List (Word × Word), xs = ps.flatMap fields
    else ∀ i left, groupFrom batch i left xs = none := by
  match xs with
  | [] => exact ⟨[],rfl⟩
  | [_] => exact fun _ _ => rfl
  | key :: x :: tail =>
    have rest := shape batch tail
    rw [show (key::x::tail).length % 2 = tail.length % 2 by simp; omega]
    split at rest
    · rename_i aligned
      rw [ite_eq_left aligned]
      obtain ⟨ps,rfl⟩ := rest
      exact ⟨(key,x)::ps,rfl⟩
    · rename_i odd
      rw [ite_eq_right odd]
      intro i left
      simp [groupFrom,rest]

private theorem hidden (s : Frame) (x : Word) (v : State) (h : Holds s.env s.sink v) :
    Holds (s.write "$row15" x).env s.sink v := by
  simpa [Holds,Frame.env_write] using h

private abbrev start (batch : List Word) (control : Word) :=
  Frame.start ["batch"] ["control"] [batch] [control]

private theorem execute (batch : List Word) (control : Word) :
    exec [batch] pay (start batch control) =
      let t := exec [batch] scan (((start batch control).write "left" control).write "valid" 1)
      t.write "$result" (t.env "valid" &&& flag (t.env "left" == 0)) := by
  have live : scan.exits = false := rfl
  simp only [pay,exec_seq,exec_skip,exec_step,Block.exits,live,Act.apply,Expr.eval,Expr.run,
    Bin.eval,Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false]
  rfl

theorem run (p : Func) (readers : p.readers = ["batch"]) (params : p.params = ["control"])
    (program : p.body = producerBody) (batch : List Word) (control : Word)
    (fit : batch.length < 2^32) :
    let r := p.run [batch] [control]
    (if r.2 != 0 then some r.1 else none) = group batch control := by
  have sized : Rows.Sized ["batch"] [(0,keys)] [batch] (start batch control) := by
    intro row member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨?_,by decide⟩
    change (BitVec.ofNat 32 batch.length).toNat = batch.length
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have check : Rows.aligned [batch] [(0,keys)] = (batch.length % 2 == 0) := by
    change ((batch.length % 2 == 0) && true) = _
    simp
  unfold Func.run Func.pass Func.start
  rw [exec_eq,readers,params,program,body,Rows.protect_exec sized (by decide),check]
  have rows := shape batch batch
  split at rows
  · rename_i aligned
    obtain ⟨xs,packed⟩ := rows
    rw [ite_eq_left (beq_iff_eq.mpr aligned),execute]
    let s := ((start batch control).write "left" control).write "valid" 1
    let t := exec [batch] scan s
    have init : Holds s.env s.sink ⟨control,1,[]⟩ := ⟨rfl,rfl,rfl⟩
    have inv : Holds t.env t.sink (foldRows (step batch) 0 ⟨control,1,[]⟩ xs) :=
      (scannedRows (outer batch fit packed) 15 0 xs packed fit (by decide) (fun _ => rfl)
        (by decide +kernel) hidden s rfl init).1
    have room : (0+xs.length)*2 < 2^32 := by
      rw [packed] at fit
      simpa [List.length_flatMap,fields,List.map_const',List.sum_replicate_nat] using fit
    have result := pairs batch xs 0 control [] room
    rw [← packed] at result
    change (if (t.env "valid" &&& flag (t.env "left" == 0)) != 0 then
      some t.sink.data.reverse else none) = _
    rw [inv.1,inv.2.1,inv.2.2]
    simpa [group,pos,settle] using result
  · rename_i odd
    rw [ite_eq_right (mt beq_iff_eq.mp odd)]
    exact (rows 0 control).symm

end Group

/-- For every word-sized reader, the checked record producer offers
precisely the same triples as the original word-at-a-time model. -/
theorem group_offer (e : Plugin.Entry) (h : e.provider = producer)
    (batch : List Word) (control : Word) (fit : batch.length < 2^32) :
    e.offer [batch] [control] = group batch control := by
  rw [Plugin.Entry.offer,h]
  exact Group.run producer producer_eq.1 producer_eq.2.1 producer_eq.2.2 batch control fit

end Lorenz.Library.Allowance.Records
