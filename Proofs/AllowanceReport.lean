import Proofs.AllowanceSource

/-!
# Reporting the remaining allowance

The checked consumer scans one word at a time. Its public offer consists
of whole triples. A missing field or an amount above its cap invalidates
the entire offer even if the consumer has already written a prefix.
-/
namespace Lorenz.Library.Allowance
open Lorenz.Stream Lorenz.Stream.Fold Scalar

/-- Keep each payee and amount in order, replacing its cap by the balance. -/
def report : List Word → Option (List Word)
  | [] => some []
  | [_] | [_,_] => none
  | key :: amount :: cap :: tail =>
    if amount ≤ cap then
      (report tail).map fun rest => key :: amount :: (cap - amount) :: rest
    else none

/-- The third output word is the exact natural-number balance.
An amount above the cap cannot be disguised by unsigned wraparound. -/
theorem report_cons_iff (key amount cap : Word) (tail out : List Word) :
    report (key :: amount :: cap :: tail) = some out ↔
      ∃ (balance : Word) (rest : List Word),
        amount.toNat + balance.toNat = cap.toNat ∧ report tail = some rest ∧
        out = key :: amount :: balance :: rest := by
  rw [report]
  constructor
  · split
    · next le =>
      intro h
      obtain ⟨rest,r,rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨cap - amount,rest,?_,r,rfl⟩
      rw [BitVec.toNat_sub_of_le le,Nat.add_sub_of_le (BitVec.le_def.mp le)]
    · intro h; contradiction
  · rintro ⟨balance,rest,total,r,rfl⟩
    have le : amount ≤ cap := BitVec.le_def.mpr (by omega)
    have eq : cap - amount = balance := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le le]
      omega
    simp [le,r,eq]

theorem report_length {rows out : List Word} (h : report rows = some out) :
    out.length = rows.length := by
  match rows with
  | [] => cases h; rfl
  | [_] | [_,_] => contradiction
  | key :: amount :: cap :: tail =>
    obtain ⟨_,rest,_,r,rfl⟩ := (report_cons_iff key amount cap tail out).mp h
    simp only [List.length_cons,report_length r]
termination_by structural rows

private def scanBody : Block → Block
  | .seq (.seq _ (.scan _ b)) _ => b
  | _ => .skip

private def item := kernel_block (scanBody consumerBody)

private structure Row where
  field : Word
  amount : Word
  valid : Word
  out : List Word

private def project (env : Env) (out : List Word) : Row :=
  ⟨env "field",env "amount",env "valid",out⟩

private def step (r : Row) (x : Word) : Row :=
  if r.field = 0 then ⟨1,r.amount,r.valid,x :: r.out⟩
  else if r.field = 1 then ⟨2,x,r.valid,x :: r.out⟩
  else if x < r.amount then ⟨0,r.amount,0,r.out⟩
  else ⟨0,r.amount,r.valid,(x - r.amount) :: r.out⟩

open scoped Fold.Steps in
private theorem visit (rs : Readers) : Fold.Implements rs "x" item project step := by
  intro f x k
  by_cases first : f.env "field" = 0#32
  · simp [item,observe,project,step,flag,first]
  by_cases second : f.env "field" = 1#32
  · simp [item,observe,project,step,flag,second]
  by_cases bad : x < f.env "amount" <;> simp [item,observe,project,step,flag,first,second,bad]

private def finish (r : Row) : Option (List Word) :=
  if (r.valid &&& flag (r.field == 0)) != 0 then some r.out.reverse else none

private def initial (f : Frame) : Frame :=
  ((f.write "field" 0).write "amount" 0).write "valid" 1

private theorem body_exec (rs : Readers) (f : Frame) :
    exec rs consumerBody f =
      let t := exec rs (.scan (.each 0 "x") item) (initial f)
      t.write "$result" (t.env "valid" &&& flag (t.env "field" == 0)) := by
  simp only [consumerBody,exec_seq,exec_skip,exec_step,Block.exits,Act.apply,
    Expr.eval,Expr.run,Bin.eval,Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false]
  rfl

private theorem scan (f : Func) (body : f.body = consumerBody) (rows : List Word) :
    let r := f.run [rows] []
    (if r.2 != 0 then some r.1 else none) = finish (rows.foldl step ⟨0,0,1,[]⟩) := by
  let t := initial (f.start [rows] [])
  have h := scanned (visit [rows]) rfl 0 t 0
  have ready : observe project t = ⟨0,0,1,[]⟩ := by
    simp [t,initial,observe,project,Frame.env_write,output_write]; rfl
  rw [ready,exec_eq] at h
  unfold Func.run Func.pass
  rw [exec_eq,body,body_exec,show rows.foldl step ⟨0,0,1,[]⟩ = _ from h.symm]
  simp [Frame.env_write,output_write,finish,observe,project,t]

/-- At a row boundary the previous amount is immaterial. Once a row
has failed, no suffix can restore validity. -/
private theorem rows_fold (rows out : List Word) (a : Word) (good : Bool) :
    finish (rows.foldl step ⟨0,a,flag good,out⟩) =
      if good then (report rows).map (out.reverse ++ ·) else none := by
  match rows with
  | [] | [_] | [_,_] => cases good <;> simp [report,step,finish,flag]
  | key :: amount :: cap :: tail =>
    by_cases ok : amount ≤ cap
    · have next := rows_fold tail ((cap - amount) :: amount :: key :: out) amount good
      simpa [report,step,ok,BitVec.not_lt.mpr ok,Function.comp_def] using next
    · have next := rows_fold tail (amount :: key :: out) amount false
      simpa [report,step,ok,BitVec.not_le.mp ok,flag] using next
termination_by structural rows

/-- No length or alignment assumption is needed. The scan never consults
a word-sized encoding of the reader length. -/
theorem report_offer (e : Plugin.Entry) (h : e.provider = consumer) (rows : List Word) :
    e.offer [rows] [] = report rows := by
  unfold Plugin.Entry.offer
  rw [h]
  exact (scan consumer consumer_eq.2.2 rows).trans (by simpa [flag] using rows_fold rows [] 0 true)

end Lorenz.Library.Allowance
