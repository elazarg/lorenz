import Lorenz.Stream.Sound
import Lorenz.Store

/-!
# A stream with one optional host call

The host lends immutable input and writable scratch. It can see scratch
even when validation fails. Only the terminal call publishes a payload.
A call spends one external `Calls` unit even when the host refuses it.
-/

namespace Lorenz.Plugin
open Scalar

structure Entry where
  provider : Stream.Func
  limit : Nat
  unary : provider.readers.length = 1
  returns : provider.returnsWord = true

structure Outcome where
  status : Nat
  sent : Option (List Word)
  deriving Repr, DecidableEq

def Outcome.spent (r : Outcome) : Nat := if r.sent.isSome then 1 else 0

def Outcome.remaining (r : Outcome) (calls : Nat) : Nat := calls - r.spent

/-- One dispatch, one test, at most one split and one invocation.
The host supplies the quota separately from the two memory regions. -/
def Entry.quote (e : Entry) (n : Nat) : Budget :=
  ⟨e.provider.cost n + 4, n + e.provider.width n, 1⟩

def Entry.admitted (e : Entry) (n : Nat) (b : Budget) : Bool :=
  if n ≤ e.limit then
    let q := e.quote n
    decide (q.steps ≤ b.steps ∧ q.cells ≤ b.cells ∧ q.frames ≤ b.frames)
  else false

theorem Entry.admitted_iff (e : Entry) (n : Nat) (b : Budget) :
    e.admitted n b = true ↔ n ≤ e.limit ∧ e.provider.cost n + 4 ≤ b.steps ∧
      n + e.provider.width n ≤ b.cells ∧ 1 ≤ b.frames := by
  by_cases h : n ≤ e.limit <;> simp [admitted, quote, h]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

def settle (out : List Word) (flag : Word) (calls : Nat) (host : List Word → Bool) : Outcome :=
  if flag = 0 then ⟨1, none⟩
  else
    match (⟨calls⟩ : Store.Quota "Calls").split 1 with
    | .inr _ => ⟨2, none⟩
    | .inl _ => ⟨if host out then 4 else 3, some out⟩

theorem settle_eq (out : List Word) (flag : Word) (calls : Nat) (host : List Word → Bool) :
    settle out flag calls host =
      if flag = 0 then ⟨1, none⟩
      else if 0 < calls then ⟨if host out then 4 else 3, some out⟩
      else ⟨2, none⟩ := by
  cases calls <;> simp [settle, Store.Quota.split]

namespace Entry

variable (e : Entry) (xs args : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool)

/-- The ABI supplies the word arguments. The length gate precedes the only pass. -/
def run : Outcome :=
  if e.admitted xs.length b then
    let r := e.provider.run [xs] args
    settle r.1 r.2 calls host
  else ⟨0, none⟩

theorem sent_iff (payload : List Word) :
    (e.run xs args b calls host).sent = some payload ↔
      e.admitted xs.length b = true ∧ (e.provider.run [xs] args).2 ≠ 0 ∧
      0 < calls ∧ payload = (e.provider.run [xs] args).1 := by
  simp only [run, settle_eq]
  split
  · split
    · simp_all
    · split
      · simp only [Option.some.injEq]
        exact ⟨fun h => ⟨by assumption, by assumption, by assumption, h.symm⟩,
          fun h => h.2.2.2.symm⟩
      · simp_all
  · simp_all

/-- For a send the split returns exactly the stated residual and debit.
Otherwise the entire grant remains with the host. -/
theorem conservation :
    let r := e.run xs args b calls host
    (⟨calls⟩ : Store.Quota "Calls").split r.spent =
      .inl (⟨r.remaining calls⟩, ⟨r.spent⟩) ∧ r.remaining calls + r.spent = calls := by
  intro r
  have paid : r.spent ≤ calls := by
    unfold Outcome.spent
    cases h : r.sent with
    | none => exact Nat.zero_le _
    | some out => exact ((e.sent_iff xs args b calls host out).mp h).2.2.1
  exact ⟨by simp [Store.Quota.split, paid, Outcome.remaining], Nat.sub_add_cancel paid⟩

/-- The pass can fill scratch even on an invalid input. Its bound is
independent of the returned flag, the word arguments and the host. -/
theorem pass_bounded :
    let r := e.provider.pass [xs] args
    r.2.Le (.tick (e.provider.cost xs.length)) ∧
      r.1.output.length ≤ e.provider.width xs.length := by
  have h : ∀ ys ∈ [xs], ys.length ≤ xs.length := by simp
  refine ⟨e.provider.work_bounded [xs] args xs.length h, ?_⟩
  simpa only [Stream.Func.run, List.length_reverse] using
    e.provider.bounded [xs] args xs.length h

/-- Borrow both regions around the framed pass and return them after
the terminal checks. The check for admission itself is host work. -/
private def charge (pass : Usage) (cells finish : Nat) : Usage :=
  let borrow : Usage := ⟨.zero, .ofGate cells 0, .zero⟩
  let release : Usage := ⟨.ofGate finish 0, .ofGate 0 cells, .zero⟩
  borrow.seq (pass.invoke.seq release)

private theorem charge_le {pass : Usage} {cells finish work room : Nat}
    (steps : pass.Le (.tick work)) (space : cells ≤ room) (tail : finish ≤ 3) :
    (charge pass cells finish).Le
      ⟨.ofGate (work + 4) 0, .ofGate room room, .ofGate 1 1⟩ := by
  unfold charge
  refine (Usage.seq_mono (.refl _)
    (Usage.seq_mono (Usage.invoke_mono steps) (.refl _))).trans ?_
  simp only [Usage.seq, Usage.Le, Usage.invoke, Usage.tick,
    Demand.Le, Demand.ofGate, Demand.zero, Demand.seq]
  omega

private def finishing (flag : Word) (calls : Nat) : Nat :=
  if flag = 0 then 1 else if 0 < calls then 3 else 2

private theorem finishing_le (flag : Word) (calls : Nat) : finishing flag calls ≤ 3 := by
  unfold finishing
  split
  · decide
  · split <;> decide

/-- Realized source usage counts the written prefix of scratch. A failed
validation pays only the test after dispatch and the pass. An exhausted
quota also pays for the split, and either host reply pays for the call. -/
def usage : Usage :=
  if e.admitted xs.length b then
    let r := e.provider.pass [xs] args
    charge r.2 (xs.length + r.1.output.length) (finishing (r.1.env "$result") calls)
  else .zero

theorem usage_bounded :
    let q := e.quote xs.length
    let u := e.usage xs args b calls
    u.Le ⟨.ofGate q.steps 0, .ofGate q.cells q.cells, .ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  dsimp only [usage]
  split
  · rename_i ok
    obtain ⟨steps, written⟩ := e.pass_bounded xs args
    have bound := charge_le steps (Nat.add_le_add_left written xs.length)
      (finishing_le ((e.provider.pass [xs] args).1.env "$result") calls)
    refine ⟨bound, Usage.Fits.mono ?_ bound⟩
    exact ((e.admitted_iff _ b).mp ok).2
  · simp [Usage.zero, Usage.Le, Usage.Fits, Demand.Le, Demand.zero, Demand.ofGate]

/-- `Modules.Replacement.streamFits_sound` supplies these pointwise inequalities.
Changing the provider can still change the validation flag or payload. -/
theorem admitted_of_replacement (old : Entry) (limit : old.limit ≤ e.limit)
    (bounds : ∀ n, e.provider.cost n ≤ old.provider.cost n ∧
      e.provider.width n ≤ old.provider.width n) {n : Nat}
    (ok : old.admitted n b = true) : e.admitted n b = true := by
  obtain ⟨length, work, cells, frame⟩ := (old.admitted_iff n b).mp ok
  obtain ⟨cost, width⟩ := bounds n
  exact (e.admitted_iff n b).mpr ⟨Nat.le_trans length limit,
    Nat.le_trans (Nat.add_le_add_right cost 4) work,
    Nat.le_trans (Nat.add_le_add_left width n) cells, frame⟩

theorem denied (gate : e.admitted xs.length b = false) :
    e.run xs args b calls host = ⟨0, none⟩ ∧ e.usage xs args b calls = .zero ∧
      (e.run xs args b calls host).remaining calls = calls := by
  simp [run, usage, gate, Outcome.remaining, Outcome.spent]

/-- Dispatch and the flag test always cost two. A nonzero flag adds one
split attempt and every sent payload adds one invocation, including refusals. -/
theorem step_debit (gate : e.admitted xs.length b = true) :
    let r := e.provider.pass [xs] args
    (e.usage xs args b calls).steps.net =
      r.2.steps.net + 2 + (if r.1.env "$result" = 0 then 0 else 1) +
        (e.run xs args b calls host).spent := by
  simp only [usage, run, gate, ite_true, Stream.Func.run, charge, Usage.seq, Usage.invoke,
    Demand.ofGate, Demand.zero, Demand.seq, finishing, settle_eq, Outcome.spent]
  split
  · simp
    omega
  · split <;> simp <;> omega

end Entry
end Lorenz.Plugin
