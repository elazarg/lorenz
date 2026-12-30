import Lorenz.Plugin.DirectPlan
import Lorenz.Plugin.MemoryMeter
import Lorenz.Wasm.DirectLift

/-!
# The actual return paths of a word plugin

Two tests precede publication. After a successful check and a nonzero
allowance the imported function sees the final slice exactly once.
Both possible replies leave the offered words on the receipt.
-/
namespace Lorenz.Plugin.DirectFinish
open Wasm Wasm.Direct

def returned (r : Outcome) := Flow.returned (BitVec.ofNat 32 r.status) r.sent

private theorem check_run (env : Env) (i : Nat) (v : Word) :
    Prefix.run (check i v) env [] =
      if env i = 0 then some (.returned v,appendCost Memory.wordTest Memory.ret)
      else some (.next env [],Memory.wordTest) := by
  have h : Prefix.run [.get i,.eqz] env [] =
      some (.next env [truth (env i == 0)],⟨2,1,0⟩) := by rfl
  change Prefix.run ([.get i,.eqz] ++ [.cond false [.const v,.ret] []]) env [] = _
  by_cases zero : env i = 0
  · rw [zero,beq_self_eq_true] at h
    rw [ite_eq_left zero,Prefix.seq h (show Prefix.run [.cond false [.const v,.ret] []] env
      [truth true] = some (.returned v,⟨3,1,1⟩) from rfl)]
    rfl
  · rw [beq_eq_false_iff_ne.mpr zero] at h
    rw [ite_eq_right zero,Prefix.seq h (show Prefix.run [.cond false [.const v,.ret] []] env
      [truth false] = some (.next env [],⟨1,0,1⟩) from rfl)]
    rfl

private theorem reply_run (env : Env) (ok : Bool) :
    Prefix.run reply env [truth ok] =
      some (.returned (if ok then 4 else 3),⟨3,1,1⟩) := by
  cases ok <;> rfl

theorem code_run (p : Plan) (m : Memory.Machine) (host : Host)
    (ok : Fits p.pages (BitVec.ofNat 32 (4 * p.scratch)) (m.env p.slots)) :
    Runs p.pages host (code p) ⟨m.env,m.mem,none⟩ []
      (returned (Memory.finish p m host)) (Memory.terminal (m.env p.result) (m.env 4)) := by
  have test := check_run m.env p.result 1
  unfold code Memory.finish Memory.terminal
  by_cases bad : m.env p.result = 0
  · rw [ite_eq_left bad] at test
    rw [ite_eq_left bad,ite_eq_left bad]
    exact ((((lift_run p.pages host test m.mem).stops _).stops _).stops _).stops _
  rw [ite_eq_right bad] at test
  rw [ite_eq_right bad,ite_eq_right bad]
  have credit := check_run m.env 4 2
  have noneLeft : (m.env 4).toNat = 0 ↔ m.env 4 = 0 :=
    ⟨fun eq => BitVec.eq_of_toNat_eq eq, fun eq => by rw [eq]; rfl⟩
  simp only [noneLeft]
  by_cases empty : m.env 4 = 0
  · rw [ite_eq_left empty] at credit
    rw [ite_eq_left empty,ite_eq_left empty]
    have stop := (lift_run p.pages host test m.mem).seq (lift_run p.pages host credit m.mem)
    exact ((stop.stops _).stops _).stops _
  rw [ite_eq_right empty] at credit
  rw [ite_eq_right empty,ite_eq_right empty]
  have pass := (lift_run p.pages host test m.mem).seq (lift_run p.pages host credit m.mem)
  have args : Prefix.run (arguments p) m.env [] =
      some (.next m.env [m.env p.slots,address p],⟨2,2,0⟩) := by rfl
  let payload := slice m.mem ((address p).toNat / 4) (m.env p.slots).toNat
  have called := (pass.seq (lift_run p.pages host args m.mem)).seq
    (Runs.call ok host m.env m.mem [])
  have done := called.seq (lift_run p.pages host (reply_run m.env (host payload))
    m.mem (some payload))
  change Runs _ _ _ _ _ (returned ⟨if host payload then 4 else 3,some payload⟩) _
  cases h : host payload <;> rw [h] at done <;> exact done

end Lorenz.Plugin.DirectFinish
