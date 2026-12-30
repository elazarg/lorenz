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

/-- Inside a scan the block and loop labels are already live. -/
def under (c : Cost) : Cost := {c with control := c.control + 2}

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

theorem load_at_run {pages base cur j : Nat} (host : Host)
    (h : Memory.index pages base (m.env cur) = some j) (i : Nat) :
    Runs pages host (loadAt base cur i) (snapshot m) []
      (.next (snapshot (m.set i (m.mem j))) []) ⟨5,2,0⟩ := by
  rw [← index_eq] at h
  exact ((address_run pages host m cur).seq
    (Runs.load h host _)).seq (Runs.set _ _ _ i _)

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
      exact load_at_run (m := m) host idx i
    · contradiction

theorem set_run (pages : Nat) (host : Host) (h : e.eval m.env = some v) (i : Nat) :
    Runs pages host (lift (Prefix.expr e) ++ [.set i]) (snapshot m) []
      (.next (snapshot (m.set i v)) []) (e.spent m.env).unary := by
  have write := (Runs.expr (m := snapshot m) pages host h []).seq (Runs.set _ _ _ i v)
  simpa [snapshot,Memory.Machine.set,combine,Prefix.pushCost,Cost.unary] using write

theorem store_at_run {cur j : Nat} (host : Host) (h : e.eval m.env = some v)
    (ok : Memory.index p.pages p.scratch (m.env cur) = some j) :
    Runs p.pages host (storeAt p cur e) (snapshot m) []
      (.next (snapshot {m with mem := store m.mem j v}) [])
      (appendCost (Memory.addressedCost (e.spent m.env)) ⟨1,2,0⟩) := by
  rw [← index_eq] at ok
  have value := Runs.expr (m := snapshot m) p.pages host h [m.env cur <<< 2]
  have write := ((address_run p.pages host m cur).seq value).seq (Runs.store ok host _ v)
  have fee : combine (combine ⟨3,2,0⟩
      (Prefix.pushCost (e.spent m.env) [m.env cur <<< 2])) ⟨1,0,0⟩ =
      appendCost (Memory.addressedCost (e.spent m.env)) ⟨1,2,0⟩ := by
    simp only [combine,Prefix.pushCost,Memory.addressedCost,appendCost,
      List.length_cons,List.length_nil,Cost.mk.injEq,true_and,and_true]
    omega
  rw [← fee]
  exact write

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
      have write := store_at_run (p := p) (m := m) (cur := p.slots) host h idx
      have paid := write.seq (inc_run p.pages host _ p.slots)
      refine ⟨?_,rfl⟩
      simpa [emit,combine,Memory.storeCost,appendCost,Nat.add_assoc,Nat.max_assoc]
        using paid
    · contradiction

theorem value_run (pages : Nat) (host : Host) (h : e.eval m.env = some v) :
    Runs pages host (lift (Prefix.expr e)) (snapshot m) []
      (.next (snapshot m) [v]) (e.spent m.env) := by
  simpa [snapshot,Prefix.pushCost] using Runs.expr (m := snapshot m) pages host h []

theorem enter_cost (a b : Cost) :
    combine a (labelCost [] b) = a.enter b := by
  simp only [combine,labelCost,Cost.enter,List.length_nil,Cost.mk.injEq]
  omega

variable {pages : Nat} {host : Host} {test x y : List Op} {cost fee : Cost}
  {u : Machine} {exit : Nat}

theorem cond_run (h : Runs pages host test (snapshot m) [] (.next (snapshot t) [v]) cost)
    (arm : Runs pages host (if v = 0 then y else x) (snapshot t) [] (.next (snapshot u) []) fee) :
    Runs pages host (test ++ [.cond false x y]) (snapshot m) []
      (.next (snapshot u) []) (cost.enter fee) := by
  rw [← enter_cost]
  exact h.seq arm.cond

theorem choose_run (h : Runs pages host test (snapshot m) [] (.next (snapshot t) [v]) cost)
    (arm : Runs pages host (if v = 0 then y else x) (snapshot t) [] (result u (exit+1)) fee) :
    Runs pages host (test ++ [.cond false x y]) (snapshot m) []
      (result u exit) (cost.enter fee) := by
  cases stop : u.stopped <;> simp only [result,stop,Bool.false_eq_true,ite_false,ite_true] at arm ⊢
  · exact cond_run h arm
  · rw [← enter_cost]
    exact h.seq arm.cond_jump

theorem branch_run (ok : e.eval m.env = some v)
    (arm : Runs pages host (if v = 0 then y else x) (snapshot m) [] (result t (exit+1)) fee) :
    Runs pages host (lift (Prefix.expr e) ++ [.cond false x y]) (snapshot m) []
      (result t exit) ((e.spent m.env).enter fee) :=
  choose_run (value_run _ _ ok) arm

theorem finish_run (pages : Nat) (host : Host) (p : Plan) (h : e.eval m.env = some v) :
    Runs pages host (finish p e) (snapshot m) [] (.next (snapshot (m.settle p v)) [])
      ((e.spent m.env).enter ⟨2,1,0⟩) ∧ (m.settle p v).stopped = m.stopped := by
  constructor
  · refine cond_run (value_run (m := m) pages host h) ?_
    unfold Memory.Machine.settle
    by_cases zero : v = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact copy_run _ _ _ _ _
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact copy_run _ _ _ _ _
  · unfold Memory.Machine.settle
    split <;> rfl

end Lorenz.Plugin.DirectBody
