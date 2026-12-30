import Lorenz.Plugin.DirectCode
import Lorenz.Plugin.Machine
import Lorenz.Wasm.DirectLift

/-!
# Word addresses, expression tails and elementary statement costs

The memory operations below expose the static byte offset and the
actual i32 shift, including its truncation. Even a wrapping shift leaves
the address aligned. The access policy may restrict the statement model
further. On a successful check the instructions use exactly its address.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct
open Memory (Machine)
open Prefix (combine)

def snapshot (m : Machine) : Direct.State := ⟨m.env,m.mem,none⟩

/-- The statement model uses a pending stop flag. In the instruction
machine the corresponding effect is a branch to the enclosing block. -/
def result (m : Machine) (exit : Nat) : Flow :=
  if m.stopped then .jump (snapshot m) exit else .next (snapshot m) []

theorem index_eq (pages base : Nat) (i : Word) :
    Direct.index pages (4 * base) (i <<< 2) = Memory.index pages base i := by
  have aligned : ((i <<< 2).toNat + 4 * base) % 4 = 0 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  simp only [Direct.index,Memory.index,Memory.byteAddress,aligned,true_and]
  rfl

theorem address_run (pages : Nat) (host : Host) (m : Machine) (cur : Nat) :
    Runs pages host (address cur) (snapshot m) []
      (.next (snapshot m) [m.env cur <<< 2]) ⟨3,2,0⟩ :=
  lift_run pages host (code := [.get cur,.const 2,.bin .shl]) (s := []) (env := m.env)
    (out := .next m.env [m.env cur <<< 2]) (fee := ⟨3,2,0⟩) rfl m.mem

theorem inc_run (pages : Nat) (host : Host) (m : Machine) (cur : Nat) :
    Runs pages host (inc cur) (snapshot m) [] (.next (snapshot (m.inc cur)) []) ⟨4,2,0⟩ :=
  lift_run pages host (code := [.get cur,.const 1,.bin .add,.set cur]) (s := []) (env := m.env)
    (out := .next (m.inc cur).env []) (fee := ⟨4,2,0⟩) rfl m.mem

theorem clear_run (pages : Nat) (host : Host) (m : Machine) (cur : Nat) :
    Runs pages host [.const 0,.set cur] (snapshot m) []
      (.next (snapshot (m.set cur 0)) []) ⟨2,1,0⟩ :=
  lift_run pages host (code := [.const 0,.set cur]) (s := []) (env := m.env)
    (out := .next (m.set cur 0).env []) (fee := ⟨2,1,0⟩) rfl m.mem

theorem copy_run (pages : Nat) (host : Host) (m : Machine) (src dst : Nat) :
    Runs pages host [.get src,.set dst] (snapshot m) []
      (.next (snapshot (m.set dst (m.env src))) []) ⟨2,1,0⟩ :=
  lift_run pages host (code := [.get src,.set dst]) (s := []) (env := m.env)
    (out := .next (m.set dst (m.env src)).env []) (fee := ⟨2,1,0⟩) rfl m.mem

variable {p : Plan} {a : Memory.Access} {m t : Machine} {e : Expr} {v : Word}

theorem load_run {cur r : Nat} (host : Host) (h : m.load p a r cur = some v) (i : Nat) :
    Runs p.pages host (load p cur r i) (snapshot m) []
      (.next (snapshot (m.set i v)) []) ⟨5,2,0⟩ := by
  unfold Memory.Machine.load at h
  cases idx : Memory.index p.pages (p.base r) (m.env cur) with
  | none => rw [idx] at h; contradiction
  | some j =>
    simp only [idx,bind,Option.bind_some] at h
    split at h
    · cases h
      rw [← index_eq] at idx
      exact ((address_run p.pages host m cur).seq
        (Runs.load idx host _)).seq (Runs.set _ _ _ i _)
    · contradiction

theorem set_run (pages : Nat) (host : Host) (h : e.eval m.env = some v) (i : Nat) :
    Runs pages host (lift (Prefix.expr e) ++ [.set i]) (snapshot m) []
      (.next (snapshot (m.set i v)) []) (e.spent m.env).unary := by
  have write := (Runs.expr (m := snapshot m) pages host h []).seq (Runs.set _ _ _ i v)
  simpa [snapshot,Memory.Machine.set,combine,Prefix.pushCost,Cost.unary] using write

theorem emit_run (host : Host) (h : e.eval m.env = some v) (ok : m.emit p a v = some t) :
    Runs p.pages host (emit p e) (snapshot m) [] (.next (snapshot t) [])
      (Memory.storeCost (e.spent m.env)) ∧ t.stopped = m.stopped := by
  unfold Memory.Machine.emit at ok
  cases idx : Memory.index p.pages p.scratch (m.env p.slots) with
  | none => rw [idx] at ok; contradiction
  | some i =>
    simp only [idx,bind,Option.bind_some] at ok
    split at ok
    · cases ok
      rw [← index_eq] at idx
      let n : Machine := {m with mem := store m.mem i v}
      have value := Runs.expr (m := snapshot m) p.pages host h [m.env p.slots <<< 2]
      have write := ((address_run p.pages host m p.slots).seq value).seq
        (Runs.store idx host _ v)
      have paid := write.seq (inc_run p.pages host n p.slots)
      refine ⟨?_,rfl⟩
      simpa [emit,snapshot,n,combine,Prefix.pushCost,Memory.storeCost,Memory.addressedCost,
        appendCost,Nat.add_assoc] using paid
    · contradiction

/-- The guard is the unsigned test followed by a depth-one branch.
Its operand is removed before either possible continuation. -/
theorem guard_run (pages : Nat) (host : Host) (m : Machine) (cur : Nat) (limit : Expr)
    (test : Bool) (ok : (Expr.bin .ge (.get cur) limit).eval m.env = some (truth test))
    (spent : (Expr.bin .ge (.get cur) limit).spent m.env = ⟨3,2,0⟩) :
    Runs pages host (guardCode cur limit) (snapshot m) []
      (if test then .jump (snapshot m) 1 else .next (snapshot m) []) ⟨4,2,0⟩ := by
  have value := Runs.expr (m := snapshot m) pages host ok []
  simp only [snapshot,spent] at value
  exact value.seq (Runs.brIf _ _ _ 1 test)

private theorem enter_cost (a b : Cost) :
    combine (Prefix.pushCost a []) (labelCost [] b) = a.enter b := by
  simp only [combine,Prefix.pushCost,labelCost,Cost.enter,List.length_nil,Cost.mk.injEq]
  omega

theorem branch_run {x y : List Op} {fee : Cost} {exit : Nat} {pages : Nat} {host : Host}
    (ok : e.eval m.env = some v)
    (arm : Runs pages host (if v = 0 then y else x) (snapshot m) [] (result t (exit+1)) fee) :
    Runs pages host (lift (Prefix.expr e) ++ [.cond false x y]) (snapshot m) []
      (result t exit) ((e.spent m.env).enter fee) := by
  have value := Runs.expr (m := snapshot m) pages host ok []
  rw [← enter_cost]
  cases stop : t.stopped <;> simp only [result,stop,Bool.false_eq_true,ite_false,ite_true] at arm ⊢
  · exact value.seq arm.cond
  · exact value.seq arm.cond_jump

theorem finish_run (pages : Nat) (host : Host) (p : Plan) (h : e.eval m.env = some v) :
    Runs pages host (finish p e) (snapshot m) [] (.next (snapshot (m.settle p v)) [])
      ((e.spent m.env).enter ⟨2,1,0⟩) ∧ (m.settle p v).stopped = m.stopped := by
  have value := Runs.expr (m := snapshot m) pages host h []
  rw [← enter_cost]
  constructor
  · refine value.seq (Runs.cond ?_)
    unfold Memory.Machine.settle
    by_cases zero : v = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact copy_run _ _ _ _ _
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact copy_run _ _ _ _ _
  · unfold Memory.Machine.settle
    split <;> rfl

end Lorenz.Plugin.DirectBody
