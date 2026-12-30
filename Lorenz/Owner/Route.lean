import Lorenz.Owner.Terminal
import Lorenz.Owner.Finish
import Lorenz.Owner.Limits

/-!
# Route one source path to a full-buffer return

Before a pass, choices can use only the caller's registers. Afterwards
the receipt can use the measured work. A branch can return the original
owner even if another branch performs a scan.
-/
namespace Lorenz.Owner
open Scalar Stream.Fold Loan.Measured

def OutputPass.complete (a : OutputPass) (n : Quantity) (prior : Charges)
    (out : Symbol) (u : Charges) : Option Stream.Block := do
  if !(a.allowed n.high) then none else
    let p ← a.terminal n (prior.seq u) out
    if !p.fits then none else return .seq a.code p.improve.body

def Paths.route (n : Quantity) (prior : Charges) : Paths → Option Stream.Block
  | .done out u => OutputPass.unchanged.complete n prior out u
  | .observe q (.done out u) => do
    let p ← Loan.Measured.check q.func
    (OutputPass.scan q p).complete n prior out u
  | .fork x y yes no => do
    if !(x.safe && y.safe && Safe (cmp x y)) then none else
      return .branch (.cond (cmp x y)) (← route n prior yes) (← route n prior no)
  | _ => none

/-- The register values and replacement that explain this path recover
the exact source usage, including the work before entering the path. -/
def Routed (xs : List Word) (s : Stream.Frame) (prior : Charges)
    (paths : Paths) (code : Stream.Block) (read : List Word → Option Observation := readFooter) : Prop :=
  ∃ v μ r, (∀ k, safeName k → v k = s.env k) ∧ paths.pick v xs μ = some r ∧
    Returns (packet (exec [xs] code s)) (result (grant v) (prior.eval v) (r.eval xs v μ)) read

variable {xs : List Word} {s : Stream.Frame} {n : Quantity}
    (len : ∀ v : Env, (∀ k, safeName k → v k = s.env k) → n.eval v = xs.length)
    (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) (start : s.output = [])
include len empty input live start

theorem OutputPass.complete_ok (a : OutputPass) (prior : Charges) (out : Symbol)
    (u : Charges) {b : Stream.Block} (ok : a.complete n prior out u = some b) :
    Routed xs s prior (a.path out u) b := by
  unfold complete at ok
  split at ok
  · contradiction
  rename_i allowed
  simp only [Bool.not_eq_true',Bool.not_eq_false] at allowed
  simp only [Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨p,hp,h⟩ := ok
  split at h
  · contradiction
  cases h
  have upper : xs.length ≤ n.high := by rw [← len s.env (fun _ _ => rfl)]; exact n.eval_le _
  let t := exec [xs] a.code s
  obtain ⟨μ,pick,data,same,active⟩ := a.exec_ok out u xs s upper allowed empty input live
  refine ⟨t.env, μ, ⟨out,u⟩, same, pick, ?_⟩
  rw [start,List.reverse_nil,List.nil_append] at data
  have cert := terminal_ok active (len _ same) data (prior.seq u) out hp
  rw [Charges.eval_seq] at cert
  simp only [exec_seq,a.exits,Bool.false_and,Bool.false_eq_true,ite_false]
  exact cert

theorem Paths.route_ok (paths : Paths) (prior : Charges) {b : Stream.Block}
    (ok : paths.route n prior = some b) : Routed xs s prior paths b := by
  induction paths generalizing b with
  | unsupported | measure => contradiction
  | done out u => exact OutputPass.complete_ok len empty input live start .unchanged prior out u ok
  | observe q next _ =>
    cases next with
    | done out u =>
      simp only [route,Bind.bind,Option.bind_eq_some_iff] at ok
      obtain ⟨p,hp⟩ := ok
      exact OutputPass.complete_ok len empty input live start (.scan q p) prior out u hp.2
    | _ => contradiction
  | fork x y yes no hy hn =>
    rw [route] at ok
    split at ok
    · contradiction
    rename_i h
    simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true] at h
    simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨a,ha,b,hb,rfl⟩ := ok
    unfold Routed
    rw [exec_if]
    split
    · rename_i yes
      obtain ⟨v,μ,r,same,pick,obs⟩ := hy ha
      refine ⟨v,μ,r,same,?_,obs⟩
      rw [← safe_eval h.2 same,cmp_ok h.1.1 h.1.2] at yes
      rwa [Paths.pick,ite_eq_left yes]
    · rename_i no
      obtain ⟨v,μ,r,same,pick,obs⟩ := hn hb
      refine ⟨v,μ,r,same,?_,obs⟩
      rw [← safe_eval h.2 same,cmp_ok h.1.1 h.1.2] at no
      rwa [Paths.pick,ite_eq_right no]

end Lorenz.Owner
