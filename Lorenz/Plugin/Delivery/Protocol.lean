import Lorenz.Plugin.Ports
import Lorenz.Plugin.Publication

/-! Ordered publication attempts share a single validated payload.
Only an explicit refusal permits another attempt. -/
namespace Lorenz.Plugin.Delivery
open Scalar

inductive Reply where
  | accept | refuse | abort
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

abbrev Host := String → List Word → Reply

structure Attempt where
  port : String
  reply : Reply
  deriving Repr, DecidableEq

structure Receipt where
  status : Option Nat
  sent : Option (List Word)
  attempts : List Attempt
  deriving Repr, DecidableEq

namespace Receipt

def spent (r : Receipt) := r.attempts.length

def remaining (r : Receipt) (calls : Nat) := calls - r.spent

/-- A failed split after a refusal costs work but spends no credit.
The ordinary plugin has already charged for its first split and call. -/
def extraSteps (r : Receipt) :=
  2 * (r.spent - 1) + if r.status = some 2 ∧ 0 < r.spent then 1 else 0

def extraOps (r : Receipt) := 4 * r.extraSteps

end Receipt

private def refused (port : String) (xs : List Word) (tail : Receipt) : Receipt :=
  ⟨tail.status,some xs,⟨port,.refuse⟩ :: tail.attempts⟩

private def visit (xs : List Word) (host : Host) : List String → Nat → Receipt
  | [], _ => ⟨some 3,none,[]⟩
  | _ :: _, 0 => ⟨some 2,none,[]⟩
  | p :: ps, n+1 =>
    match host p xs with
    | .accept => ⟨some 4,some xs,[⟨p,.accept⟩]⟩
    | .refuse => refused p xs (visit xs host ps n)
    | .abort => ⟨none,some xs,[⟨p,.abort⟩]⟩

def finish (ports : Ports) (pub : Publication) (calls : Nat) (host : Host) : Receipt :=
  match pub with
  | .denied => ⟨some 0,none,[]⟩
  | .invalid => ⟨some 1,none,[]⟩
  | .offer xs => visit xs host ports.names calls

/-- Recover the complete receipt from the first binary reply. The host
records whether a negative reply was a refusal or an interrupted call. -/
def resume (ports : Ports) (first : Outcome) (calls : Nat) (host : Host) : Receipt :=
  match first.sent with
  | none => ⟨some first.status,none,[]⟩
  | some xs =>
    if first.status = 4 then ⟨some 4,some xs,[⟨ports.first,.accept⟩]⟩
    else if host ports.first xs = .abort then ⟨none,some xs,[⟨ports.first,.abort⟩]⟩
    else refused ports.first xs (visit xs host ports.rest (calls - 1))

variable (ports : Ports) (pub : Publication) (calls : Nat) (host : Host)

theorem resume_finish :
    resume ports (pub.finish calls (fun xs => host ports.first xs == .accept)) calls host =
      finish ports pub calls host := by
  cases pub with
  | denied | invalid => rfl
  | offer xs =>
    cases calls with
    | zero => rfl
    | succ n =>
      cases h : host ports.first xs <;>
        simp [resume,Publication.finish,finish,Ports.names,visit,h]

/-- A denied split always leaves an untried port.
Exhausting the ports takes precedence over a zero balance. -/
private structure Path (names : List String) (funds : Nat) (r : Receipt) : Prop where
  paid : r.spent ≤ funds
  order : r.attempts.map Attempt.port <+: names
  prior : ∀ a ∈ r.attempts.dropLast, a.reply = .refuse
  abort : r.status = none ↔ r.attempts.getLast?.map Attempt.reply = some .abort
  accept : r.status = some 4 ↔ r.attempts.getLast?.map Attempt.reply = some .accept
  empty : r.status = some 2 →
    r.spent = funds ∧ r.spent < names.length ∧ ∀ a ∈ r.attempts, a.reply = .refuse
  declined : r.status = some 3 →
    r.spent = names.length ∧ ∀ a ∈ r.attempts, a.reply = .refuse

private theorem Path.prepend {names : List String} {n : Nat} {r : Receipt}
    (h : Path names n r) (p : String) (xs : List Word) :
    Path (p :: names) (n+1) (refused p xs r) := by
  constructor
  · exact Nat.succ_le_succ h.paid
  · obtain ⟨suffix,eq⟩ := h.order
    exact ⟨suffix, by simp [refused,eq]⟩
  · by_cases e : r.attempts = []
    · simp [refused,e]
    · simp only [refused,List.dropLast_cons_of_ne_nil e]
      exact List.forall_mem_cons.mpr ⟨rfl,h.prior⟩
  · by_cases e : r.attempts = []
    · simpa [refused,e] using h.abort
    · simpa only [refused,List.getLast?_cons_of_ne_nil e] using h.abort
  · by_cases e : r.attempts = []
    · simpa [refused,e] using h.accept
    · simpa only [refused,List.getLast?_cons_of_ne_nil e] using h.accept
  · intro empty
    have ⟨all,less,no⟩ := h.empty empty
    exact ⟨congrArg Nat.succ all, Nat.succ_lt_succ less, List.forall_mem_cons.mpr ⟨rfl,no⟩⟩
  · intro declined
    have ⟨all,no⟩ := h.declined declined
    exact ⟨congrArg Nat.succ all, List.forall_mem_cons.mpr ⟨rfl,no⟩⟩

private theorem path_visit (xs : List Word) (ps : List String) :
    Path ps calls (visit xs host ps calls) := by
  induction ps generalizing calls with
  | nil => constructor <;> simp [visit,Receipt.spent]
  | cons p ps ih =>
    cases calls with
    | zero => constructor <;> simp [visit,Receipt.spent]
    | succ n =>
      rw [visit]
      split
      · constructor <;> simp [Receipt.spent]
      · exact (ih n).prepend p xs
      · constructor <;> simp [Receipt.spent]

private theorem path_finish :
    Path ports.names calls (finish ports pub calls host) := by
  cases pub with
  | denied | invalid => constructor <;> simp [finish,Receipt.spent]
  | offer xs => exact path_visit calls host xs _

theorem spent_le_calls : (finish ports pub calls host).spent ≤ calls :=
  (path_finish ports pub calls host).paid

theorem ordered : (finish ports pub calls host).attempts.map Attempt.port <+: ports.names :=
  (path_finish ports pub calls host).order

theorem spent_le_count : (finish ports pub calls host).spent ≤ ports.count := by
  simpa [Receipt.spent,Ports.names,Ports.count] using
    (ordered ports pub calls host).length_le

theorem prior_refusals :
    ∀ a ∈ (finish ports pub calls host).attempts.dropLast, a.reply = .refuse :=
  (path_finish ports pub calls host).prior

theorem abort_iff : (finish ports pub calls host).status = none ↔
    (finish ports pub calls host).attempts.getLast?.map Attempt.reply = some .abort :=
  (path_finish ports pub calls host).abort

theorem accept_iff : (finish ports pub calls host).status = some 4 ↔
    (finish ports pub calls host).attempts.getLast?.map Attempt.reply = some .accept :=
  (path_finish ports pub calls host).accept

theorem exhausted (h : (finish ports pub calls host).status = some 2) :
    (finish ports pub calls host).spent = calls ∧
    (finish ports pub calls host).spent < ports.count ∧
    ∀ a ∈ (finish ports pub calls host).attempts, a.reply = .refuse :=
  (path_finish ports pub calls host).empty h

theorem declined (h : (finish ports pub calls host).status = some 3) :
    (finish ports pub calls host).spent = ports.count ∧
    ∀ a ∈ (finish ports pub calls host).attempts, a.reply = .refuse :=
  (path_finish ports pub calls host).declined h

theorem extraSteps_le : (finish ports pub calls host).extraSteps ≤ ports.reserve := by
  let r := finish ports pub calls host
  have le : r.spent ≤ ports.rest.length + 1 := spent_le_count ports pub calls host
  change r.extraSteps ≤ 2 * ports.rest.length
  unfold Receipt.extraSteps
  split
  · rename_i h
    have lt : r.spent < ports.rest.length + 1 := (exhausted ports pub calls host h.1).2.1
    omega
  · omega

theorem extraOps_le : (finish ports pub calls host).extraOps ≤ ports.overhead := by
  have h := extraSteps_le ports pub calls host
  unfold Receipt.extraOps Ports.overhead
  unfold Ports.reserve at h
  omega

theorem conserved : (finish ports pub calls host).remaining calls +
    (finish ports pub calls host).spent = calls :=
  Nat.sub_add_cancel (spent_le_calls ports pub calls host)

/-- All attempts, including refused and interrupted calls, can be paid
by one split from the caller's original quota. -/
theorem split_paid :
    (⟨calls⟩ : Store.Quota "Calls").split (finish ports pub calls host).spent =
      .inl (⟨(finish ports pub calls host).remaining calls⟩,
            ⟨(finish ports pub calls host).spent⟩) := by
  simp [Store.Quota.split,spent_le_calls,Receipt.remaining]

theorem sent_eq :
    (finish ports pub calls host).sent =
      match pub with
      | .offer xs => if 0 < calls then some xs else none
      | _ => none := by
  cases pub with
  | denied | invalid => rfl
  | offer xs =>
    cases calls with
    | zero => rfl
    | succ n => cases h : host ports.first xs <;> simp [finish,Ports.names,visit,h,refused]

private theorem visit_replies (xs : List Word) (ps : List String) :
    ∀ a ∈ (visit xs host ps calls).attempts, host a.port xs = a.reply := by
  induction ps generalizing calls with
  | nil => simp [visit]
  | cons p ps ih =>
    cases calls with
    | zero => simp [visit]
    | succ n =>
      cases h : host p xs <;> simp [visit,h,refused]
      exact ih n

/-- Every attempted import saw the same words, including on abort. -/
theorem replies (xs : List Word) :
    ∀ a ∈ (finish ports (.offer xs) calls host).attempts, host a.port xs = a.reply :=
  visit_replies calls host xs _

end Lorenz.Plugin.Delivery
