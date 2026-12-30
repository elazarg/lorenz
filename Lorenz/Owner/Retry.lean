import Lorenz.Owner.Commit
import Lorenz.Owner.Route

/-!
# One physical pass, one charge per logical attempt

Select a pass before choosing a path. The proof checks every use against
the same observed run. Reservation, refunds, retries and final admission
are decided afterwards, with the measured width and work available.
-/
namespace Lorenz.Owner.Paths
open Scalar Stream.Fold Loan.Measured

def candidate : Paths → Option Emission
  | .measure q _ => some q
  | .fork _ _ yes no => candidate yes <|> candidate no
  | _ => none

/-- A destination policy chooses how to publish or discard the measured
suffix. The planner shares every other part of the retry protocol. -/
abbrev Commit := Emission → Charges → Symbol → Option Stream.Block

def post (finish : Commit) (q : Emission) (n : Quantity) (prior : Charges) : Paths → Option Stream.Block
  | .done out u => finish q (prior.seq u) out
  | .measure r next =>
    if q.reuses r n.high then post finish q n prior next else none
  | .fork x y yes no => do
    if x.safe && y.safe then
      return .branch (.cond (cmp x y)) (← post finish q n prior yes) (← post finish q n prior no)
    else none
  | .observe .. | .unsupported => none

def SoundAt (finish : Commit) (read : List Word → Option Observation)
    (xs : List Word) (t : Stream.Frame) (μ : Rewrite) (q : Emission) : Prop :=
  ∀ (u : Charges) (out : Symbol) {b : Stream.Block}, finish q u out = some b →
    Returns (packet (exec [xs] b t))
      (if (u.eval t.env).Fits (grant t.env) then some (out.eval xs t.env μ,u.eval t.env) else none)
      read

private theorem post_ok {finish : Commit} {read : List Word → Option Observation} {xs : List Word} {t : Stream.Frame} {n : Quantity} {q : Emission}
    {μ : Rewrite} (sound : SoundAt finish read xs t μ q)
    (paid : q.Agrees xs t.env μ) (len : n.eval t.env = xs.length)
    (charge : q.steps.eval t.env = (t.env tally).toNat)
    (prior : Charges) (paths : Paths) {b : Stream.Block}
    (ok : paths.post finish q n prior = some b) :
    ∃ r, paths.pick t.env xs μ = some r ∧
      Returns (packet (exec [xs] b t)) (result (grant t.env) (prior.eval t.env) (r.eval xs t.env μ))
        read := by
  induction paths generalizing b with
  | unsupported | observe => contradiction
  | done out u =>
    have ret := sound (prior.seq u) out ok
    rw [Charges.eval_seq] at ret
    exact ⟨⟨out,u⟩,rfl,ret⟩
  | measure r next ih =>
    rw [post] at ok
    split at ok
    · rename_i same
      have bound : xs.length ≤ n.high := by rw [← len]; exact n.eval_le _
      rw [pick,ite_eq_left (Emission.reuses_ok same bound paid charge)]
      exact ih ok
    · contradiction
  | fork x y yes no hy hn =>
    rw [post] at ok
    split at ok
    · rename_i safe
      obtain ⟨sx,sy⟩ := Bool.and_eq_true_iff.mp safe
      simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨a,ha,b,hb,rfl⟩ := ok
      simp only [pick,exec_if,cmp_ok sx sy]
      split
      · exact hy ha
      · exact hn hb
    · contradiction

def retryWith (finish : Commit) (paths : Paths) (n : Quantity) (prior : Charges) (lift : Bool) :
    Option (Stream.Block × Stream.Block) := do
  let q ← paths.candidate
  return (← q.speculate n.high lift, ← paths.post finish q n prior)

theorem retryWith_ok {xs : List Word} {s : Stream.Frame} {n : Quantity} {finish : Commit}
    {read : List Word → Option Observation}
    (saved : Nat → Word)
    (len : ∀ v : Env, (∀ k, safeName k → v k = s.env k) → n.eval v = xs.length)
    (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) (start : s.output = []) (mark : s.sink.mark = 0)
    (sound : ∀ {q : Emission} {t : Stream.Frame} {μ : Rewrite}, μ.saved = saved →
      (∀ k, safeName k → t.env k = s.env k) → q.Agrees xs t.env μ →
      t.stopped = false → t.sink.mark = 0 → t.output.reverse = μ.output t.env →
      SoundAt finish read xs t μ q)
    (paths : Paths) (prior : Charges) {a b : Stream.Block} {lift : Bool}
    (ok : paths.retryWith finish n prior lift = some (a,b)) :
    ∃ v, ∃ μ : Rewrite, ∃ r, (∀ k, safeName k → v k = s.env k) ∧ μ.saved = saved ∧ paths.pick v xs μ = some r ∧
      Returns (packet (exec [xs] (.seq a b) s)) (result (grant v) (prior.eval v) (r.eval xs v μ)) read := by
  simp only [retryWith,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨q,_,a,ha,b,hb,rfl,rfl⟩ := ok
  have bound : xs.length ≤ n.high := by rw [← len s.env (fun _ _ => rfl)]; exact n.eval_le _
  obtain ⟨μ,paid,sent,same,live,checkpoint,charge⟩ :=
    q.speculate_ok ha xs s bound empty input live start
  let observed := { μ with saved }
  have final := sound (μ := observed) (q := q) (t := exec [xs] a s)
    rfl same paid live (checkpoint.trans mark) sent
  obtain ⟨r,picked,receipt⟩ := post_ok final paid (len _ same) charge prior paths hb
  refine ⟨(exec [xs] a s).env,observed,r,same,rfl,picked,?_⟩
  simp only [exec_seq,Emission.speculate_exits ha,Bool.false_and,Bool.false_eq_true,ite_false]
  exact receipt

def retry (paths : Paths) (n : Quantity) (prior : Charges) (lift : Bool) :=
  paths.retryWith (fun q => q.commit n) n prior lift

theorem retry_ok {xs : List Word} {s : Stream.Frame} {n : Quantity}
    (len : ∀ v : Env, (∀ k, safeName k → v k = s.env k) → n.eval v = xs.length)
    (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) (start : s.output = []) (mark : s.sink.mark = 0)
    (paths : Paths) (prior : Charges) {a b : Stream.Block} {lift : Bool}
    (ok : paths.retry n prior lift = some (a,b)) : Routed xs s prior paths (.seq a b) (readChoice xs) := by
  obtain ⟨v,μ,r,same,_,picked,receipt⟩ := retryWith_ok (read := readChoice xs)
    (finish := fun q => q.commit n) (fun _ => 0) len empty input live start mark
    (fun _ same paid live mark sent => Emission.commit_ok paid live mark (len _ same) sent)
    paths prior ok
  exact ⟨v,μ,r,same,picked,receipt⟩

end Lorenz.Owner.Paths
