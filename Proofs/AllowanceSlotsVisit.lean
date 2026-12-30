import Proofs.AllowanceSlotsSource
import Proofs.AllowanceSlotsModel

/-!
# One payment in the running-totals producer

The first two totals are updated in delivery order. The mark stays
zero, so every emitted word remains eligible for an update. Other
payees use the previously verified scan over complete records.
-/
namespace Lorenz.Library.Allowance.Slots
open Lorenz.Stream Lorenz.Stream.Fold Scalar Payout.Batch

namespace Group

def keys := ["p.payee","p.amount"]

private def append (total : String) : Block :=
  .seq (.seq (.seq .skip (.step (.emit (.var "p.payee")))) (.step (.emit (.var total))))
    (.step (.emit (.lit 0)))

private def bump (i : Word) : Block :=
  let hit := Block.seq .skip (.step (.assign "hit" (.lit 0)))
  .seq hit (.step (.update (.lit i) "old" (.bin .add (.var "old") (.var "p.amount")) "hit"))

private def fallback : Block :=
  let init := Block.seq (.seq .skip (.step (.assign "first" (.lit 1))))
    (.step (.assign "total" (.lit 0)))
  .seq (.seq init (Records.innerAt 10))
    (.branch (.cond (.var "first")) (.seq .skip (append "total")) .skip)

private def choose : Block :=
  let first := Block.seq (.seq (.seq .skip (.step (.assign "a" (.var "p.payee"))))
    (.step (.assign "b" (.var "a")))) (append "p.amount")
  let second := Block.seq (.seq .skip (.step (.assign "b" (.var "p.payee")))) (append "p.amount")
  let b := Block.seq .skip (.branch (.cond (.bin .eq (.var "p.payee") (.var "b"))) (bump 4) fallback)
  let openB := Block.seq .skip (.branch (.cond (.bin .eq (.var "b") (.var "a"))) second b)
  let a := Block.seq .skip (.branch (.cond (.bin .eq (.var "p.payee") (.var "a"))) (bump 1) openB)
  .branch (.cond (.bin .eq (.var "i") (.lit 0))) first a

def visit : Block :=
  let bad := Expr.bin .bor (.bin .eq (.var "p.amount") (.lit 0))
    (.bin .gt (.var "p.amount") (.var "left"))
  let stop := Block.seq (.seq .skip (.step (.assign "left" (.lit 1)))) (.step .stop)
  let check := Block.seq .skip (.branch (.cond bad) stop .skip)
  let debit := Block.step (.assign "left" (.bin .sub (.var "left") (.var "p.amount")))
  .seq (.seq check debit) choose

def Holds (e : Env) (s : Sink) (v : State) : Prop :=
  e "left" = v.left ∧ e "a" = v.a ∧ e "b" = v.b ∧ s.mark = 0 ∧ s.data.reverse = v.out

private def Done (f t : Frame) (v : State) : Prop :=
  Holds t.env t.sink v ∧ t.cursors = f.cursors ∧ t.stopped = false

open scoped Fold.Steps in
/-- A miss is a no-op for both the checked update and the list operation. -/
private theorem bump_ok (rs : Readers) (i : Word) (f : Frame) (v : State) (x : Word)
    (live : f.stopped = false) (inv : Holds f.env f.sink v) (amt : f.env "p.amount" = x) :
    Done f (exec rs (bump i) f) {v with out := addAt v.out i.toNat x} := by
  obtain ⟨left,a,b,mark,out⟩ := inv
  cases old : f.sink.pending? i.toNat with
  | none =>
    have miss := (Sink.pending?_eq_none_iff ..).mp old
    have short : v.out.length ≤ i.toNat := by
      rw [← out,List.length_reverse,Sink.length_eq]
      omega
    simp [Done,Holds,bump,old,live,left,a,b,mark,out,addAt,List.set_eq_of_length_le short]
  | some w =>
    obtain ⟨lo,hi,atIdx⟩ := (Sink.pending?_eq_some_iff ..).mp old
    rw [out] at atIdx
    simp [Done,Holds,bump,old,live,left,a,b,mark,amt,Sink.put_data _ _ _ lo hi,out,addAt,atIdx]

open scoped Fold.Steps in
private theorem visit_exec (batch : List Word) (f : Frame) (live : f.stopped = false) :
    exec [batch] visit f =
      if f.env "p.amount" ≠ 0 ∧ f.env "p.amount" ≤ f.env "left" then
        exec [batch] choose (f.write "left" (f.env "left" - f.env "p.amount"))
      else {(f.write "left" 1) with stopped := true} := by
  by_cases zero : f.env "p.amount" = 0#32
  · simp [visit,zero,flag,live]
  by_cases over : f.env "left" < f.env "p.amount"
  · simp [visit,zero,flag,live,over,BitVec.not_le.mpr over]
  · simp [visit,zero,flag,live,over,BitVec.not_lt.mp over]

@[local simp] private theorem mark_push (s : Sink) (x : Word) : (s.push x).mark = s.mark := rfl

open scoped Fold.Steps in
private theorem fallback_ok (batch : List Word) {xs : List (Word × Word)}
    (fit : batch.length < 2^32) (packed : batch = xs.flatMap Records.fields)
    (f : Frame) (v : State) (j : Nat) (key : Word) (inside : j < 2^32)
    (live : f.stopped = false) (inv : Holds f.env f.sink v)
    (index : f.env "i" = BitVec.ofNat 32 j) (payee : f.env "p.payee" = key) :
    Done f (exec [batch] fallback f) (if firstAt key (Records.pos j) 0 batch then
      {v with out := v.out ++ [key,amount key batch,0]} else v) := by
  obtain ⟨left,a,b,mark,out⟩ := inv
  let start := (f.write "first" 1#32).write "total" 0#32
  have no : (Records.innerAt 10).exits = false := rfl
  obtain ⟨first,total,sink,cursors,done,keep⟩ :=
    Records.inner_scanAt 10 (by decide +kernel) batch start j fit packed inside
      (by simp [start,index]) live (by simp [start]) rfl
  have read : start.env "p.payee" = key := by simp [start,payee]
  rw [read] at first total
  have p := (keep "p.payee" (by decide)).trans read
  have l := (keep "left" (by decide)).trans (show start.env "left" = v.left by simp [start,left])
  have u := (keep "a" (by decide)).trans (show start.env "a" = v.a by simp [start,a])
  have w := (keep "b" (by decide)).trans (show start.env "b" = v.b by simp [start,b])
  unfold start at first total p l u w sink cursors done
  cases own : firstAt key (Records.pos j) 0#32 batch
  · simp [Done,Holds,fallback,no,first,own,flag,l,u,w,sink,
      cursors,done,mark,out]
  · have sum := total (by simp [first,own,flag])
    simp [Done,Holds,fallback,no,first,own,flag,l,u,w,sink,
      cursors,done,mark,out,append,p,sum]

open scoped Fold.Steps in
private theorem choose_ok (batch : List Word) {xs : List (Word × Word)}
    (fit : batch.length < 2^32) (packed : batch = xs.flatMap Records.fields)
    (f : Frame) (v : State) (j : Nat) (key x : Word) (inside : j < 2^32)
    (live : f.stopped = false) (inv : Holds f.env f.sink v)
    (index : f.env "i" = BitVec.ofNat 32 j) (payee : f.env "p.payee" = key)
    (amt : f.env "p.amount" = x) :
    Done f (exec [batch] choose f) (record batch v j key x) := by
  have ⟨left,a,b,mark,out⟩ := inv
  by_cases zero : j = 0
  · simp [Done,Holds,record,choose,append,index,zero,left,payee,amt,live,mark,out,flag]
  have nz : BitVec.ofNat 32 j ≠ 0#32 := by
    intro h
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt inside] at eq
    exact zero eq
  by_cases one : key = v.a
  · simp [record,choose,index,zero,nz,payee,a,one,flag]
    exact bump_ok [batch] 1 f v x live inv amt
  by_cases fresh : v.b = v.a
  · simp [Done,Holds,record,choose,append,index,zero,nz,payee,amt,left,a,b,one,fresh,
      live,mark,out,flag]
  by_cases two : key = v.b
  · simp [record,choose,index,zero,nz,payee,a,b,fresh,two,flag]
    exact bump_ok [batch] 4 f v x live inv amt
  · simp [record,choose,index,zero,nz,payee,a,b,one,fresh,two,flag]
    exact fallback_ok batch fit packed f v j key inside live inv index payee

theorem outer (batch : List Word) {xs : List (Word × Word)}
    (fit : batch.length < 2^32) (packed : batch = xs.flatMap Records.fields) :
    ImplementsRows [batch] keys (some "i") visit Records.fields Holds (step batch) := by
  rintro f v j ⟨key,x⟩ inside live ⟨left,a,b,mark,out⟩
  let p := bindRow (some "i") j f keys (Records.fields (key,x))
  have l : p.env "left" = v.left := by simp [p,bindRow,keys,Records.fields,Frame.env_write,left]
  have u : p.env "p.amount" = x := by simp [p,bindRow,keys,Records.fields,Frame.env_write]
  have run : p.stopped = false := live
  rw [visit_exec batch p run,u,l]
  simp only [step]
  split
  · refine choose_ok batch fit packed (p.write "left" (v.left-x)) {v with left := v.left-x}
      j key x inside live ?_ ?_ ?_ ?_
    · simp [Holds,p,bindRow,keys,Records.fields,Frame.env_write,a,b,sink_write,mark,out]
    all_goals simp [p,bindRow,keys,Records.fields,Frame.env_write]
  · simp [Holds,p,bindRow,keys,Records.fields,Frame.env_write,env_mk,a,b,sink_write,mark,out,
      cursors_write]

end Group

end Lorenz.Library.Allowance.Slots
