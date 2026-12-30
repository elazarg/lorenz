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

def post (q : Emission) (n : Quantity) (prior : Charges) : Paths → Option Stream.Block
  | .done out u => q.commit n (prior.seq u) out
  | .measure r next =>
    if q.reuses r n.high then post q n prior next else none
  | .fork x y yes no => do
    if x.safe && y.safe then
      return .branch (.cond (cmp x y)) (← post q n prior yes) (← post q n prior no)
    else none
  | .observe .. | .unsupported => none

private theorem post_ok {xs : List Word} {t : Stream.Frame} {n : Quantity} {q : Emission}
    {μ : Rewrite} (paid : q.Agrees xs t.env μ) (live : t.stopped = false)
    (mark : t.sink.mark = 0) (len : n.eval t.env = xs.length)
    (sent : t.output.reverse = μ.output t.env)
    (charge : q.steps.eval t.env = (t.env tally).toNat)
    (prior : Charges) (paths : Paths) {b : Stream.Block}
    (ok : paths.post q n prior = some b) :
    ∃ r, paths.pick t.env xs μ = some r ∧
      Returns (packet (exec [xs] b t)) (result (grant t.env) (prior.eval t.env) (r.eval xs t.env μ))
        (readChoice xs) := by
  induction paths generalizing b with
  | unsupported | observe => contradiction
  | done out u =>
    have ret := Emission.commit_ok paid live mark len sent (prior.seq u) out ok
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

def retry (paths : Paths) (n : Quantity) (prior : Charges) (lift : Bool) :
    Option (Stream.Block × Stream.Block) := do
  let q ← paths.candidate
  return (← q.speculate n.high lift, ← paths.post q n prior)

theorem retry_ok {xs : List Word} {s : Stream.Frame} {n : Quantity}
    (len : ∀ v : Env, (∀ k, safeName k → v k = s.env k) → n.eval v = xs.length)
    (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) (start : s.output = []) (mark : s.sink.mark = 0)
    (paths : Paths) (prior : Charges) {a b : Stream.Block} {lift : Bool}
    (ok : paths.retry n prior lift = some (a,b)) : Routed xs s prior paths (.seq a b) (readChoice xs) := by
  simp only [retry,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨q,_,a,ha,b,hb,rfl,rfl⟩ := ok
  have bound : xs.length ≤ n.high := by rw [← len s.env (fun _ _ => rfl)]; exact n.eval_le _
  obtain ⟨μ,paid,sent,same,live,checkpoint,charge⟩ :=
    q.speculate_ok ha xs s bound empty input live start
  obtain ⟨r,picked,receipt⟩ :=
    post_ok paid live (checkpoint.trans mark) (len _ same) sent charge prior paths hb
  refine ⟨(exec [xs] a s).env,μ,r,same,picked,?_⟩
  simp only [exec_seq,Emission.speculate_exits ha,Bool.false_and,Bool.false_eq_true,ite_false]
  exact receipt

end Lorenz.Owner.Paths
