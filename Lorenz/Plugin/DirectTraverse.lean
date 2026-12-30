import Lorenz.Plugin.DirectIndex
import Lorenz.Plugin.DirectMerge

/-!
# Entering, testing and advancing the five traversal forms

A zip saves its stop position once, after clearing its cursor. A
countdown clamps the input once. A merge keeps two cursors and advances
only the selected one. The loop proof uses the same back-edge rule
for all five forms, independent of these details.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct
open Memory (Machine)
open Prefix (combine)

def startFee : Traversal → Cost
  | .zip .. => ⟨9,4,0⟩
  | .merge .. => ⟨4,1,0⟩
  | .down .. => ⟨7,4,0⟩
  | .each .. | .times .. => ⟨2,1,0⟩

def testFee : Traversal → Cost
  | .merge .. => ⟨7,3,0⟩
  | .down .. => ⟨2,1,0⟩
  | _ => ⟨3,2,0⟩

def guardFee (t : Traversal) := combine (testFee t) ⟨1,0,0⟩

def edgeFee : Traversal → Cost
  | .down .. | .merge .. => ⟨1,0,0⟩
  | _ => ⟨5,2,0⟩

private theorem min_eval {x y : Expr} {env : Env} {s t : Word}
    (a : x.eval env = some s) (b : y.eval env = some t) :
    (Expr.select x y (.bin .lt x y)).eval env = some (min s t) := by
  rw [Expr.eval,Expr.eval,a,b]
  change some (if truth (s < t) = 0 then t else s) = _
  by_cases lt : s < t
  · rw [decide_eq_true lt,ite_eq_right (show truth true ≠ 0 by decide)]
    rw [BitVec.lt_def] at lt
    simp only [BitVec.min_def,BitVec.le_def,ite_eq_left (Nat.le_of_lt lt)]
  · rw [decide_eq_false lt,ite_eq_left (show truth false = 0 from rfl)]
    rw [BitVec.lt_def] at lt
    simp only [BitVec.min_def,BitVec.le_def]
    split
    · exact congrArg some (BitVec.eq_of_toNat_eq (by omega))
    · rfl

theorem start_run (pages : Nat) (host : Host) (m : Machine) {cur : Nat} {t : Traversal}
    (safe : separate cur t = true) :
    Runs pages host (start cur t) (snapshot m) []
      (.next (snapshot (m.startLoop t cur)) []) (startFee t) := by
  cases t with
  | each | times => exact clear_run pages host m cur
  | merge =>
    exact (clear_run pages host m cur).seq (clear_run pages host _ (cur+1))
  | down n i =>
    exact set_run (m := m) pages host
      (min_eval (x := .const (BitVec.ofNat 32 n)) (y := .get i) rfl rfl) cur
  | zip a b x y =>
    simp only [separate,decide_eq_true_iff] at safe
    let u := m.set cur 0
    have left : (Expr.get (lenSlot a)).eval u.env = some (m.env (lenSlot a)) := by
      simp [u,Expr.eval,Memory.Machine.set,Wasm.store,safe.1]
    have right : (Expr.get (lenSlot b)).eval u.env = some (m.env (lenSlot b)) := by
      simp [u,Expr.eval,Memory.Machine.set,Wasm.store,safe.2]
    exact (clear_run pages host m cur).seq
      (set_run (m := u) pages host (min_eval left right) (cur+1))

private theorem finished_eval (m : Machine) (cur : Nat) (t : Traversal) :
    (finished cur t).eval m.env = some (truth (m.done t cur)) := by
  cases t with
  | each | times | zip => rfl
  | merge => exact congrArg some (truth_and _ _)
  | down =>
    change some (truth (m.env cur == 0)) = some (truth (decide (m.env cur = 0)))
    exact congrArg some (congrArg truth (Bool.eq_iff_iff.mpr (by simp)))

theorem guard_run (pages : Nat) (host : Host) (m : Machine) (cur : Nat) (t : Traversal) :
    Runs pages host (guardCode cur t) (snapshot m) []
      (if m.done t cur then .jump (snapshot m) 1 else .next (snapshot m) []) (guardFee t) := by
  have value := value_run (m := m) pages host (finished_eval m cur t)
  have paid : (finished cur t).spent m.env = testFee t := by cases t <;> rfl
  rw [paid] at value
  exact value.seq (Runs.brIf pages host _ 1 (m.done t cur))

theorem advance_run {p : Plan} {a : Memory.Access} {m u : Machine}
    {cur : Nat} {t : Traversal} {fee : Cost} (host : Host)
    (ok : m.advance p a t cur = some (u,fee)) :
    ∃ c, fee = under c ∧ u.stopped = m.stopped ∧
      Runs p.pages host (advance p cur t) (snapshot m) [] (.next (snapshot u) []) c := by
  cases t with
  | each r i =>
    simp only [Memory.Machine.advance,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨v,h,rfl,rfl⟩ := ok
    exact ⟨⟨5,2,0⟩,rfl,rfl,load_run host h i⟩
  | zip r s x y =>
    simp only [Memory.Machine.advance,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨v,first,w,second,rfl,rfl⟩ := ok
    exact ⟨⟨10,2,0⟩,rfl,rfl,(load_run host first x).seq (load_run host second y)⟩
  | merge => exact merge_run host ok
  | times =>
    cases ok
    exact ⟨⟨0,0,0⟩,rfl,rfl,Runs.nil _ _ _ _⟩
  | down n i =>
    cases ok
    let v := m.env cur - 1
    have dec : Prefix.run [.get cur,.const 1,.bin .sub] m.env [] =
        some (.next m.env [v],⟨3,2,0⟩) := rfl
    have saved := (lift_run p.pages host dec m.mem).seq (Runs.tee _ _ _ cur v)
    exact ⟨⟨5,2,0⟩,rfl,rfl,saved.seq (Runs.set _ _ _ i v)⟩

theorem edge_run (pages : Nat) (host : Host) (m : Machine) (cur : Nat) (t : Traversal) :
    Runs pages host (edge cur t) (snapshot m) []
      (.jump (snapshot (m.next t cur)) 0) (edgeFee t) := by
  cases t with
  | merge | down => exact Runs.br pages host (snapshot m) 0
  | each | zip | times =>
    exact (inc_run pages host m cur).seq (Runs.br pages host _ 0)

end Lorenz.Plugin.DirectBody
