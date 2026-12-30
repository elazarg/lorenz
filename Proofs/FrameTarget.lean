import Proofs.FrameTargetBody

/-!
# The checked frame report for every payload and grant

All decisions on word registers agree with the natural-number plan.
In particular a failed early guard cannot hide an affordable plan.
-/
namespace Lorenz.Library.FrameTarget
open Lorenz.Stream Lorenz.Stream.Fold Scalar Plugin

private theorem test (a : Bool) : (¬flag a = 0#32) ↔ a = true := by cases a <;> decide

private theorem both (a b : Bool) : flag a &&& flag b = flag (a && b) := by
  cases a <;> cases b <;> rfl

private def read (f : Frame) : Report :=
  ⟨(f.env "path").toNat,(f.env "m").toNat,(f.env "draw").toNat,
   (f.env "refund").toNat,(f.env "peak").toNat⟩

private structure Initial (f : Frame) (n fuel space : Nat) : Prop where
  size : (f.env "n").toNat = n
  fuelEq : (f.env "fuel").toNat = fuel
  spaceEq : (f.env "space").toNat = space
  unpaid : f.env "paid" = 0
  empty : f.output = []

private structure Sized (f : Frame) (n z fuel space : Nat) : Prop
    extends Initial f n fuel space where
  count : (f.env "zeros").toNat = z
  width : (f.env "m").toNat = n + z + 2
  cut : (f.env "cut").toNat = n + 2 + (n + z + 2)
  path : (f.env "path").toNat = 0
  draw : (f.env "draw").toNat = 29 + 17*n + 4*z
  refund : (f.env "refund").toNat = 0
  peak : (f.env "peak").toNat = n + 3

private theorem guard (f : Frame) (n fuel space : Nat)
    (small : n ≤ 4096) (h : Initial f n fuel space) :
    (Code.minimum.eval f.env != 0) = true ↔
      2 ≤ (f.env "depth").toNat ∧ n+3 ≤ space ∧ 29 + 17*n ≤ fuel := by
  simp [Code.minimum,Expr.eval,Expr.run,Bin.eval,both,test,BitVec.le_def,
    h.size,h.fuelEq,h.spaceEq]
  omega

open scoped Fold.Steps in
private theorem sized (xs : List Word) (f : Frame) (fuel space : Nat)
    (small : xs.length ≤ 4096) (h : Initial f xs.length fuel space) :
    Sized (exec [xs] Code.size f) xs.length (xs.count 0) fuel space := by
  obtain ⟨z,n,s,u,p,o⟩ := measured xs f
  have valid : xs.count 0#32 ≤ xs.length := List.count_le_length
  have closed : Code.measured.exits = false := rfl
  constructor
  · constructor <;>
      simp [Code.size,closed,Code.set,n,s,u,p,o,h.size,h.fuelEq,h.spaceEq,h.unpaid,h.empty]
  all_goals
    simp [Code.size,closed,Code.set,Code.cost,z,n,h.size,word] <;> omega

open scoped Fold.Steps in
private theorem choose (xs : List Word) (f : Frame) (n z fuel space : Nat)
    (h : Sized f n z fuel space) :
    let t := exec [xs] (Code.branch (.bin .le (.var "m") (.lit 4096)) Code.reserve) f
    read t = plan n z space ∧ (t.env "fuel").toNat = fuel ∧ result t = ([],0) := by
  have enough : 1#32 ≤ f.env "m" := BitVec.le_def.mpr (by simp [h.width])
  simp [Code.reserve,Code.branch,Code.set,Code.cost,test,BitVec.le_def,BitVec.lt_def,
    h.width,h.cut,h.spaceEq]
  simp [BitVec.toNat_eq,h.cut,h.spaceEq]
  unfold plan
  dsimp only
  repeat' split
  all_goals
    first | omega
          | simp [read,result,Code.fail,Code.retry,Code.direct,Code.set,
              h.size,h.count,h.path,h.width,h.draw,h.refund,h.peak,h.cut,
              h.fuelEq,h.unpaid,h.empty,BitVec.toNat_sub_of_le enough] <;> omega

open scoped Fold.Steps in
private theorem success (xs : List Word) (f : Frame)
    (empty : f.output = []) (enough : (read f).refund ≤ (read f).draw) :
    result (exec [xs] Code.success f) = ((read f).words xs,1) := by
  have ok : f.env "refund" ≤ f.env "draw" := BitVec.le_def.mpr enough
  have debit : word ((f.env "draw").toNat - (f.env "refund").toNat) =
      f.env "draw" - f.env "refund" := by
    rw [← BitVec.toNat_sub_of_le ok]
    rw [word,BitVec.ofNat_toNat]
    rfl
  let t := exec [xs] Code.header f
  have head : t.output.reverse = (read f).header ∧ t.env "paid" = 1 ∧
      (t.env "path").toNat = (read f).path := by
    simp [t,Code.header,Code.set,Code.emit,read,Report.header,Frame.output,
      show f.sink.data = [] from empty,show BitVec.ofNat 32 _ = _ from debit]
  have closed : Code.header.exits = false := rfl
  simp [Code.success,Code.branch,closed,test,BitVec.le_def,Report.words]
  change result (if 2 ≤ (t.env "path").toNat then exec [xs] Code.wire t else t) = _
  rw [head.2.2]
  split
  · rw [framed,head.1,head.2.1]
    rfl
  · simp [result,head.1,head.2.1]

private theorem paid (xs : List Word) (f : Frame) (r : Report) (fuel : Nat)
    (state : read f = r ∧ (f.env "fuel").toNat = fuel ∧ result f = ([],0))
    (refund : r.refund ≤ r.draw) :
    result (exec [xs] (Code.branch (.bin .ge (.var "fuel") (.var "draw")) Code.success) f) =
      if r.draw ≤ fuel then (r.words xs,1) else ([],0) := by
  have empty : f.output = [] := by simpa [result] using congrArg Prod.fst state.2.2
  have draw : (f.env "draw").toNat = r.draw := congrArg Report.draw state.1
  simp [Code.branch,exec_if,Expr.eval,Expr.run,Bin.eval,test,BitVec.le_def,draw,state.2.1]
  split
  · rw [success _ _ empty (by rw [state.1]; exact refund),state.1]
    rfl
  · exact state.2.2

private theorem charge (xs : List Word) (f : Frame) (fuel space : Nat)
    (small : xs.length ≤ 4096) (h : Initial f xs.length fuel space) :
    let r := plan xs.length (xs.count 0) space
    result (exec [xs] Code.finish f) =
      if r.draw ≤ fuel then (r.words xs,1) else ([],0) := by
  have closed : Code.priced.exits = false := rfl
  have fixed : Code.size.exits = false := rfl
  simp only [Code.finish,exec_seq,closed,Bool.false_and,Bool.false_eq_true,ite_false]
  apply paid
  · simp only [Code.priced,exec_seq,fixed,Bool.false_and,Bool.false_eq_true,ite_false]
    exact choose xs _ _ _ _ _ (sized xs f fuel space small h)
  · exact (fields _ _ _ small List.count_le_length).2.2.2.1

def answer : Option (List Word) → List Word × Word
  | some ys => (ys,1)
  | none => ([],0)

private theorem guarded (xs : List Word) (f : Frame) (fuel space depth : Nat)
    (small : xs.length ≤ 4096) (h : Initial f xs.length fuel space)
    (hd : (f.env "depth").toNat = depth) :
    result (exec [xs] (Code.branch Code.minimum Code.finish) f) =
      answer (request xs fuel space depth) := by
  have low := (fields xs.length (xs.count 0) space small List.count_le_length).2.2.1
  simp only [Code.branch,exec_if,guard f _ _ _ small h,hd,exec_skip,request]
  split
  · rename_i granted
    rw [charge xs f fuel space small h]
    simp only [granted.1,granted.2.1,true_and]
    split <;> rfl
  · rw [ite_eq_right (by omega)]
    simp [result,h.empty,h.unpaid,answer]

/-- The returned flag and the entire output, including the empty scratch
prefix on rejection. No restriction on the values of any grant word. -/
theorem run (xs : List Word) (fuel space depth : Word) (small : xs.length ≤ 4096) :
    entry.provider.run [xs] [fuel,space,depth] =
      answer (request xs fuel.toNat space.toNat depth.toNat) := by
  let f := exec [xs] Code.init
    (Frame.start ["payload"] ["fuel","space","depth"] [xs] [fuel,space,depth])
  have init : Initial f xs.length fuel.toNat space.toNat := by
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have closed : Code.init.exits = false := rfl
  have fixed : (Block.seq Code.init (Code.branch Code.minimum Code.finish)).exits = false := rfl
  unfold Func.run Func.pass Func.start
  rw [checked,layout.readers,layout.params]
  simp only [exec_eq,Code.body,exec_seq,fixed,closed,Bool.false_and,Bool.false_eq_true,ite_false]
  exact guarded xs f _ _ _ small init rfl

theorem offer (xs : List Word) (fuel space depth : Word) (small : xs.length ≤ 4096) :
    entry.offer [xs] [fuel,space,depth] =
      request xs fuel.toNat space.toNat depth.toNat := by
  unfold Entry.offer
  rw [run _ _ _ _ small]
  cases request xs fuel.toNat space.toNat depth.toNat <;> rfl

theorem peak (xs : List Word) (fuel space depth : Word) (small : xs.length ≤ 4096) :
    (entry.provider.pass [xs] [fuel,space,depth]).1.sink.high =
      ((request xs fuel.toNat space.toNat depth.toNat).getD []).length := by
  rw [Func.peak_eq _ _ _ (by rw [checked]; rfl),run _ _ _ _ small]
  cases request xs fuel.toNat space.toNat depth.toNat <;> rfl

end Lorenz.Library.FrameTarget
