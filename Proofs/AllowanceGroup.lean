import Proofs.AllowanceFastScan
import Proofs.AllowanceModel

/-!
# Grouping validated payments before the allowance lookup

Both providers test for the first occurrence of a payee. Only a first
occurrence needs a complete sum. The visit on a key may emit the payee,
then the amount visit validates the payment and completes the row.
-/
namespace Lorenz.Library.Allowance
open Lorenz.Stream Lorenz.Stream.Fold Scalar Payout.Batch

namespace Group

private def setup : Block → Block
  | .seq (.seq init _) _ => init
  | _ => .skip

private def paymentArm : Block → Block
  | .seq (.seq .skip (.branch _ yes _)) _ => yes
  | _ => .skip

private def init := kernel_block (setup producerBody)
private def amountPart := kernel_block (paymentArm ((Payout.bodies 0 "x" producerBody).headD .skip))

variable (field : String) (inner : Block)

private def idPart : Block :=
  let cursor := Block.seq .skip (.step (.assign "cursor" (.lit 0)))
  let state := cursor.seq (.step (.assign field (.lit 0)))
  let first := state.seq (.step (.assign "first" (.lit 1)))
  let total := first.seq (.step (.assign "sum" (.lit 0)))
  let scan := total.seq (.scan (.each 0 "y") inner)
  scan.seq (.branch (.cond (.var "first")) (.seq .skip (.step (.emit (.var "x")))) .skip)

private def visit : Block :=
  let test := Test.cond (.bin .band (.var "position") (.lit 1))
  let choose := Block.branch test amountPart (idPart field inner)
  .seq (.seq .skip choose) (.step (.assign "position" (.bin .add (.var "position") (.lit 1))))

/-- Check both parsed bodies against this common outer program. The
inner scan can use its own private state word. -/
def program : Block :=
  .seq (.seq init (.scan (.each 0 "x") (visit field inner)))
    (.step (.assign "$result" (.bin .band (.var "valid") (.bin .eq (.var "left") (.lit 0)))))

private def prep (f : Frame) :=
  (((f.write "cursor" 0).write field 0).write "first" 1).write "sum" 0

private theorem id_part (batch : List Word) (f : Frame) :
    exec [batch] (idPart field inner) f =
      let t := exec [batch] (.scan (.each 0 "y") inner) (prep field f)
      if t.env "first" != 0 then {t with sink := t.sink.push (t.env "x")} else t := by
  simp only [idPart,exec_seq,exec_skip,exec_if,exec_step,Block.exits,
    Act.apply,Expr.eval,Expr.run,Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false]
  rfl

private structure State where
  pos : Word
  valid : Bool
  left : Word
  first : Bool
  sum : Word
  out : List Word

/-- A duplicate may leave a partial sum. The amount visit emits the sum
only for a first occurrence and every new key resets it. -/
private def Holds (e : Env) (s : Sink) (a : State) : Prop :=
  e "position" = a.pos ∧ e "valid" = flag a.valid ∧ e "left" = a.left ∧
    e "first" = flag a.first ∧ (a.first = true → e "sum" = a.sum) ∧ s.data = a.out

private def onKey (batch : List Word) (a : State) (x : Word) : State :=
  let own := firstAt x a.pos 0 batch
  {a with
    pos := a.pos + 1, first := own, sum := amount x batch,
    out := if own then x :: a.out else a.out}

private def onAmount (a : State) (x : Word) : State :=
  let ok := x ≠ 0 ∧ x ≤ a.left
  {a with
    pos := a.pos + 1, valid := a.valid && decide ok,
    left := if ok then a.left - x else a.left,
    out := if a.first then 0 :: a.sum :: a.out else a.out}

private def step (batch : List Word) (a : State) (x : Word) : State × Bool :=
  (if a.pos &&& 1#32 = 0#32 then onKey batch a x else onAmount a x,false)

private def advance (f : Frame) := f.write "position" (f.env "position" + 1)

private def Agrees (f t : Frame) (a : State) : Prop :=
  Holds t.env t.sink a ∧ t.cursors = f.cursors ∧ t.stopped = false

variable (fresh : field ∉ ["cursor","first","sum","x","position","valid","left"])
  (check : Inner field inner)

include fresh check in
private theorem key (batch : List Word) (f : Frame) (a : State) (x : Word)
    (live : f.stopped = false) (h : Holds f.env f.sink a) :
    Agrees f (advance (exec [batch] (idPart field inner) (f.write "x" x))) (onKey batch a x) := by
  obtain ⟨pos,valid,balance,_,_,out⟩ := h
  let u := prep field (f.write "x" x)
  let t := exec [batch] (.scan (.each 0 "y") inner) u
  simp at fresh
  obtain ⟨cursorNe,firstNe,sumNe,xNe,posNe,validNe,leftNe⟩ := fresh
  have ready : u.env "cursor" = 0 ∧ u.env field = 0 ∧ u.env "first" = 1 ∧ u.env "sum" = 0 := by
    simp [u,prep,Frame.env_write,Ne.symm cursorNe,firstNe,sumNe]
  obtain ⟨cursor,initial,initialFirst,zero⟩ := ready
  obtain ⟨first,total,sink,cur,done,others⟩ := check batch u live cursor initial initialFirst zero
  have keep (k : String) (fresh : k ∉ ["cursor","first",field,"sum","y"]) :
      t.env k = (f.write "x" x).env k := by
    refine (others k fresh).trans ?_
    simp at fresh
    simp [u,prep,Frame.env_write,fresh]
  have eligible : t.env "first" = flag (firstAt x a.pos 0 batch) := by
    refine first.trans ?_
    simp [u,prep,Frame.env_write,pos,Ne.symm xNe,Ne.symm posNe]
  have summed (own : firstAt x a.pos 0#32 batch) : t.env "sum" = amount x batch := by
    refine (total (eligible.trans (by simp [own,flag]))).trans ?_
    simp [u,prep,Frame.env_write,Ne.symm xNe]
  have preserved : t.sink.data = a.out ∧ t.cursors = f.cursors ∧ t.stopped = false :=
    ⟨(congrArg Sink.data sink).trans out,cur,done⟩
  rw [id_part]
  change Agrees f (advance (if t.env "first" != 0 then
    {t with sink := t.sink.push (t.env "x")} else t)) _
  cases own : firstAt x a.pos 0#32 batch <;>
    simp [advance,Agrees,Holds,onKey,eligible,summed,own,env_mk,Frame.env_write,flag,
      sink_write,cursors_write,stopped_write,keep "x" (by simp [Ne.symm xNe]),
      keep "position" (by simp [Ne.symm posNe]),keep "valid" (by simp [Ne.symm validNe]),
      keep "left" (by simp [Ne.symm leftNe]),pos,valid,balance,preserved]

open scoped Fold.Steps in
private theorem payment (batch : List Word) (f : Frame) (a : State) (x : Word)
    (live : f.stopped = false) (h : Holds f.env f.sink a) :
    Agrees f (advance (exec [batch] amountPart (f.write "x" x))) (onAmount a x) := by
  obtain ⟨pos,valid,balance,first,sum,out⟩ := h
  cases own : a.first <;> by_cases zero : x = 0#32 <;> by_cases over : a.left < x
  all_goals
    first | have le := BitVec.not_lt.mp over | have le := BitVec.not_le.mpr over
    simp [advance,Agrees,Holds,onAmount,amountPart,flag, *]

open scoped Fold.Steps in
private theorem word (rs : Readers) (f : Frame) :
    exec rs (visit field inner) f =
      advance (if f.env "position" &&& 1#32 = 0#32 then exec rs (idPart field inner) f
        else exec rs amountPart f) := by
  have key_live : (idPart field inner).exits = false := rfl
  have payment_live : amountPart.exits = false := rfl
  simp [visit,advance,key_live,payment_live]

include fresh check in
private theorem outer (batch : List Word) :
    ImplementsUntil [batch] "x" (visit field inner) Holds (step batch) := by
  intro f a x k live inv
  simp only [exec_eq,word,step,Frame.env_write,
    ite_eq_right (show "position" ≠ "x" by decide),inv.1]
  split
  · exact key field inner fresh check batch f a x live inv
  · exact payment batch f a x live inv

private def settle (a : State) : Option (List Word) :=
  if (flag a.valid &&& flag (a.left == 0)) != 0 then some a.out.reverse else none

/-- The provider checks the parity of the entire batch at the start.
The model discovers a dangling key at the end. Tracking the earlier
payment checks separately lets us compare both decisions on any suffix. -/
private theorem pairs (batch xs : List Word) (a : State) (prior : Bool)
    (even : a.pos &&& 1#32 = 0#32)
    (ok : a.valid = (decide (xs.length % 2 = 0) && prior)) :
    settle (foldUntil (step batch) a xs) =
      if prior then (groupFrom batch a.pos a.left xs).map (a.out.reverse ++ ·) else none := by
  match xs with
  | [] =>
    cases prior <;> by_cases done : a.left = 0#32 <;>
      simp [foldUntil,settle,flag,groupFrom,ok,done]
  | [x] => simp [foldUntil,step,even,onKey,settle,flag,ok,groupFrom]
  | key :: x :: tail =>
    let k := onKey batch a key
    let next := onAmount k x
    let good := decide (x ≠ 0 ∧ x ≤ a.left)
    have parity : (key::x::tail).length % 2 = tail.length % 2 := by
      rw [List.length_cons,List.length_cons]
      omega
    have valid : next.valid = (decide (tail.length % 2 = 0) && (prior && good)) := by
      simp only [next,k,onKey,onAmount,good,ok,parity,Bool.and_assoc]
    have oddPos : k.pos &&& 1#32 ≠ 0#32 := odd even
    rw [foldUntil]
    simp only [step,even,ite_true,Bool.false_eq_true,ite_false]
    change settle (foldUntil (step batch) k (x::tail)) = _
    rw [foldUntil]
    simp only [step,oddPos,Bool.false_eq_true,ite_false]
    rw [pairs batch tail next (prior && good) (even_next even) valid,groupFrom]
    cases prior <;> by_cases paid : x ≠ 0#32 ∧ x ≤ a.left <;>
      cases own : firstAt key a.pos 0#32 batch <;>
      simp [good,paid,own,next,k,onAmount,onKey,Function.comp_def]

private def initial (batch : List Word) (control : Word) : State :=
  ⟨0,decide (batch.length % 2 = 0),control,false,0,[]⟩

private def start (batch : List Word) (control : Word) : Frame :=
  let f := Frame.start ["batch"] ["control"] [batch] [control]
  let valid := flag ((BitVec.ofNat 32 batch.length &&& 1) == 0)
  let ready := (f.write "valid" valid).write "position" 0
  ((ready.write "left" control).write "first" 0).write "sum" 0

private theorem ready (batch : List Word) (control : Word) :
    let f := start batch control
    Holds f.env f.sink (initial batch control) := by
  refine ⟨rfl,?_,rfl,rfl,fun _ => rfl,rfl⟩
  change flag ((BitVec.ofNat 32 batch.length &&& 1) == 0) =
    flag (decide (batch.length % 2 = 0))
  have low : BitVec.ofNat 32 batch.length &&& 1#32 = 0#32 ↔ batch.length % 2 = 0 := by
    rw [even_iff,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32)]
  simp [flag,low]

private theorem execute (batch : List Word) (control : Word) :
    exec [batch] (program field inner) (Frame.start ["batch"] ["control"] [batch] [control]) =
      let t := exec [batch] (.scan (.each 0 "x") (visit field inner)) (start batch control)
      t.write "$result" (t.env "valid" &&& flag (t.env "left" == 0)) := by
  simp only [program,init,exec_seq,exec_skip,exec_step,Block.exits,Act.apply,Expr.eval,Expr.run,
    Bin.eval,Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false]
  rfl

include fresh check in
/-- The result is independent of the stream's published prices. Position
and sum arithmetic here agree with the word-based model at any length. -/
theorem runWith (p : Func) (readers : p.readers = ["batch"]) (params : p.params = ["control"])
    (body : p.body = program field inner) (batch : List Word) (control : Word) :
    let r := p.run [batch] [control]
    (if r.2 != 0 then some r.1 else none) = group batch control := by
  let t := exec [batch] (.scan (.each 0 "x") (visit field inner)) (start batch control)
  let a := initial batch control
  let final := foldUntil (step batch) a batch
  have inv : Holds t.env t.sink final :=
    (scannedUntil (outer field inner fresh check batch) 0 (start batch control) 0 rfl
      (ready batch control)).1
  have done : settle final = group batch control := by
    unfold final
    rw [pairs batch batch a true (by simp [a,initial]) (by simp [a,initial])]
    simp [a,initial,group]
  obtain ⟨_,valid,left,_,_,out⟩ := inv
  unfold Func.run Func.pass Func.start
  rw [exec_eq,readers,params,body,execute]
  change (if (t.env "valid" &&& flag (t.env "left" == 0)) != 0 then
    some t.sink.data.reverse else none) = _
  rw [valid,left,out]
  exact done

theorem run (p : Func) (readers : p.readers = ["batch"]) (params : p.params = ["control"])
    (body : p.body = producerBody) (batch : List Word) (control : Word) :
    let r := p.run [batch] [control]
    (if r.2 != 0 then some r.1 else none) = group batch control :=
  runWith "same" (Payout.batchVisit false) (by decide) batch_visit p readers params
    (body.trans (by kernel_rfl)) batch control

end Group

/-- A successful first pass supplies exactly the model's rows, including
the reserved zero word in each row. No size or validity premise is needed. -/
theorem group_offer (e : Plugin.Entry) (h : e.provider = producer)
    (batch : List Word) (control : Word) :
    e.offer [batch] [control] = group batch control := by
  rw [Plugin.Entry.offer,h]
  exact Group.run producer producer_eq.1 producer_eq.2.1 producer_eq.2.2 batch control

namespace Fast

theorem group_offer (e : Plugin.Entry) (h : e.provider = producer)
    (batch : List Word) (control : Word) :
    e.offer [batch] [control] = group batch control := by
  rw [Plugin.Entry.offer,h]
  exact Group.runWith "field" batchVisit (by decide) batch_visit producer
    producer_eq.1 producer_eq.2.1 (producer_eq.2.2.trans (by kernel_rfl)) batch control

end Fast
end Lorenz.Library.Allowance
