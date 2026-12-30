import Lorenz.Plugin.DirectOps

/-!
# Checked reader and pending indices

The first use of an index is an unsigned comparison. The i32 shift
appears only on the hit path. In an update, the two comparisons
straddle a live operand. They precede both the load and the optional
store, and a miss does not evaluate the replacement expression.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct
open Memory (Machine)
open Prefix (combine)

theorem truth_and (a b : Bool) : truth a &&& truth b = truth (a && b) := by
  cases a <;> cases b <;> rfl

theorem flag_run (pages : Nat) (host : Host) (m : Machine) (i : Nat) (v : Word) :
    Runs pages host [.const v,.set i] (snapshot m) []
      (.next (snapshot (m.set i v)) []) ⟨2,1,0⟩ :=
  lift_run pages host (code := [.const v,.set i]) (s := []) (env := m.env)
    (out := .next (m.set i v).env []) (fee := ⟨2,1,0⟩) rfl m.mem

private theorem probe_fee (c : Cost) :
    combine (combine c ⟨1,1,0⟩) ⟨2,2,0⟩ = probeTest c := by
  simp only [combine,probeTest,Cost.mk.injEq,true_and]
  omega

private theorem pending_fee (c : Cost) :
    combine (combine (combine c ⟨1,1,0⟩) ⟨2,2,0⟩) ⟨4,3,0⟩ = Memory.pendingGuardCost c := by
  simp only [combine,Memory.pendingGuardCost,Cost.unary,Cost.binary,Cost.mk.injEq,true_and]
  omega

variable {p : Plan} {a : Memory.Access} {m out : Machine} {e : Expr} {k v : Word}
  {cur hit old : Nat} {fee : Cost}

theorem probe_guard_run (pages : Nat) (host : Host) (cur r : Nat) (h : e.eval m.env = some k) :
    let t := m.set cur k
    Runs pages host (probeGuard cur r e) (snapshot m) []
      (.next (snapshot t) [truth (k.toNat < (t.env (lenSlot r)).toNat)]) (probeTest (e.spent m.env)) := by
  let t := m.set cur k
  have test : Prefix.run [.get (lenSlot r),.bin .lt] t.env [k] =
      some (.next t.env [truth (k.toNat < (t.env (lenSlot r)).toNat)],⟨2,2,0⟩) := rfl
  dsimp only
  rw [← probe_fee]
  exact ((value_run (m := m) pages host h).seq (Runs.tee pages host _ cur k)).seq
    (lift_run pages host test t.mem)

private theorem pending_guard_run (host : Host) (p : Plan) (cur : Nat)
    (h : e.eval m.env = some k) :
    let t := m.set cur k
    let ok := (t.env (p.slots+1)).toNat ≤ k.toNat ∧ (t.env cur).toNat < (t.env p.slots).toNat
    Runs p.pages host (pendingGuard p cur e) (snapshot m) []
      (.next (snapshot t) [truth (decide ok)]) (Memory.pendingGuardCost (e.spent m.env)) := by
  let t := m.set cur k
  let lo := decide ((t.env (p.slots+1)).toNat ≤ k.toNat)
  let hi := decide ((t.env cur).toNat < (t.env p.slots).toNat)
  have lower : Prefix.run [.get (p.slots+1),.bin .ge] t.env [k] =
      some (.next t.env [truth lo],⟨2,2,0⟩) := rfl
  have upper : Prefix.run [.get cur,.get p.slots,.bin .lt,.bin .band] t.env [truth lo] =
      some (.next t.env [truth lo &&& truth hi],⟨4,3,0⟩) := rfl
  rw [truth_and] at upper
  dsimp only
  rw [← pending_fee,Bool.decide_and]
  exact (((value_run (m := m) p.pages host h).seq (Runs.tee p.pages host _ cur k)).seq
    (lift_run p.pages host lower t.mem)).seq (lift_run p.pages host upper t.mem)

private theorem pending_eq {j : Nat} (ok : m.pendingAt p a cur = some j) :
    Memory.index p.pages p.scratch (m.env cur) = some j := by
  unfold Memory.Machine.pendingAt at ok
  cases read : Memory.index p.pages p.scratch (m.env cur) with
  | none => rw [read] at ok; contradiction
  | some i =>
    simp only [read,bind,Option.bind_some] at ok
    split at ok
    · exact ok
    · contradiction

private theorem put_run (host : Host) (h : e.eval m.env = some v)
    (ok : m.put p a cur v = some out) :
    Runs p.pages host (storeAt p cur e) (snapshot m) [] (.next (snapshot out) [])
      (appendCost (Memory.addressedCost (e.spent m.env)) ⟨1,2,0⟩) ∧ out.stopped = m.stopped := by
  unfold Memory.Machine.put at ok
  cases read : m.pendingAt p a cur with
  | none => rw [read] at ok; contradiction
  | some j =>
    simp only [read,bind,Option.bind_some] at ok
    split at ok
    · cases ok
      exact ⟨store_at_run (p := p) (m := m) (cur := cur) host h (pending_eq read),rfl⟩
    · contradiction

theorem update_run (host : Host) {value : Option Expr}
    (ok : m.update p a cur e old value hit = (some out,fee)) :
    Runs p.pages host (update p cur e old value hit) (snapshot m) [] (.next (snapshot out) []) fee ∧
      out.stopped = m.stopped := by
  cases h : e.eval m.env with
  | none => simp [Memory.Machine.update,h] at ok
  | some k =>
    let t := m.set cur k
    have test := pending_guard_run (m := m) host p cur h
    dsimp only at test
    simp only [Memory.Machine.update,h] at ok
    by_cases inside : (t.env (p.slots+1)).toNat ≤ k.toNat ∧
        (t.env cur).toNat < (t.env p.slots).toNat
    case neg =>
      rw [ite_eq_right inside] at ok
      cases ok
      rw [decide_eq_false inside] at test
      refine ⟨cond_run test ?_,rfl⟩
      rw [ite_eq_left (show truth false = 0 from rfl)]
      exact flag_run p.pages host t hit 0
    rw [ite_eq_left inside] at ok
    rw [decide_eq_true inside] at test
    cases read : t.pendingAt p a cur with
    | none => rw [read] at ok; cases ok
    | some j =>
      let u := t.set old (t.mem j)
      have load := load_at_run (m := t) (cur := cur) host (pending_eq read) old
      rw [read] at ok
      cases value with
      | none =>
        cases ok
        refine ⟨cond_run test ?_,rfl⟩
        rw [ite_eq_right (show truth true ≠ 0 by decide)]
        exact load.seq (flag_run p.pages host u hit 1)
      | some expr =>
        cases eval : expr.eval u.env with
        | none => simp [eval,u,t] at ok
        | some v =>
          cases written : u.put p a cur v with
          | none => simp [eval,written,u,t] at ok
          | some r =>
            have write := put_run (m := u) host eval written
            have path := (load.seq write.1).seq (flag_run p.pages host r hit 1)
            simp only [eval,written,u,t] at ok
            cases ok
            refine ⟨cond_run test ?_,write.2⟩
            rw [ite_eq_right (show truth true ≠ 0 by decide)]
            simpa only [Option.elim,combine,appendCost,Nat.add_assoc,Nat.max_assoc] using path

end Lorenz.Plugin.DirectBody
