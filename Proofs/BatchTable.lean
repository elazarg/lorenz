import Proofs.AllowanceTable
import Proofs.BatchMeter
import Proofs.BatchOperations

/-!
# Guest reservations from an installed length table

A request can reach any shorter decoded length. The least ceiling
dominating those rows is the running maximum, even when the supplier's
operation prices drop at some lengths. Use the actual row after decoding.
-/
namespace Lorenz.Library.Batch
open Scalar BatchOperations
open Allowance (Policy)

/-- Include the row for zero words. -/
def prefixMax (cost : Nat → Nat) : Nat → Nat
  | 0 => cost 0
  | n+1 => max (prefixMax cost n) (cost (n+1))

theorem prefixMax_le_iff (cost : Nat → Nat) (n limit : Nat) :
    prefixMax cost n ≤ limit ↔ ∀ i, i ≤ n → cost i ≤ limit := by
  induction n with
  | zero => simp [prefixMax]
  | succ n ih =>
    rw [prefixMax,Nat.max_le,ih]
    constructor
    · rintro ⟨prior,last⟩ i le
      rcases Nat.eq_or_lt_of_le le with rfl | h
      · exact last
      · exact prior i (Nat.le_of_lt_succ h)
    · exact fun h => ⟨fun i le => h i (Nat.le_succ_of_le le),h _ (Nat.le_refl _)⟩

theorem le_prefixMax (cost : Nat → Nat) {i n : Nat} (le : i ≤ n) :
    cost i ≤ prefixMax cost n :=
  (prefixMax_le_iff cost n _).mp (Nat.le_refl _) i le

namespace Installed

/-- The reservation before touching a wire of the given exact length. -/
def reserve (cost : Nat → Nat) (b : Nat) :=
  if b ≤ 2560 then decode b + prefixMax cost (maxDecoded b) + BatchOperations.audit (maxReport b)
  else decode b

/-- Stage ceilings after observing lengths. Each invocation with a
receipt counts, even if the invocation denied its source grant. -/
def charges (cost : Nat → Nat) (b : Nat) (x : Receipt) :=
  decode b +
  (if x.initial.report.isSome then cost (x.initial.decoded.getD []).length else 0) +
  (if x.reply.isSome then BatchOperations.audit (x.initial.sent.getD []).length else 0)

theorem charges_le (cost : Nat → Nat) {b d : Nat} {x : Receipt}
    (sizes : Lengths b d x) (long : 2560 < b → x.initial.report = none ∧ x.reply = none) :
    charges cost b x ≤ reserve cost b := by
  by_cases small : b ≤ 2560
  · rw [charges,reserve,ite_eq_left small]
    refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ?_) ?_
    · split
      · next h =>
        obtain ⟨xs,seen,le⟩ := sizes.policy h
        rw [seen,Option.getD_some]
        exact le_prefixMax cost le
      · exact Nat.zero_le _
    · split
      · next h =>
        obtain ⟨ys,sent,_,le⟩ := sizes.append h
        rw [sent,Option.getD_some]
        exact audit_mono le
      · exact Nat.zero_le _
  obtain ⟨absent,stop⟩ := long (Nat.lt_of_not_le small)
  simp [charges,reserve,small,absent,stop]

/-- The policy column is quoted with the control word omitted. This
is exactly what the host reserves, including a denied or aborted stage. -/
theorem measured (p : Policy) (r : Request) (m : MemoryState)
    (fits : r.input.wire.length ≤ 13104) :
    let t := BatchMeter.WithPolicy.measure p r m
    let x := WithPolicy.run p r m
    let spent := charges p.operations r.input.wire.length x
    t.bill.ops ≤ spent ∧ spent ≤ reserve p.operations r.input.wire.length := by
  let t := BatchMeter.WithPolicy.measure p r m
  let x := WithPolicy.run p r m
  let s := WithPolicy.reference p r m
  have eq : x = Batch.run s m := WithPolicy.same_receipt p r m
  have sizes : Lengths r.input.wire.length r.audit.length x := by
    rw [eq]
    exact lengths s m (Nat.le_refl _)
  have ok := BatchMeter.WithPolicy.checked p r m
  have receipt : t.receipt = x := ok.receipt
  refine ⟨?_,charges_le _ sizes ?_⟩
  · change t.decode.bill.ops + t.policy.bill.ops + t.audit.bill.ops ≤ charges _ _ x
    rw [charges]
    refine Nat.add_le_add (Nat.add_le_add (Nat.le_trans ok.decode.charged ?_) ?_) ?_
    · change (BatchMeter.decode r.input m.input).quote ≤ _
      rw [BatchMeter.decode,ite_eq_left fits]
      change min (Varint.decoder.plan.boundAt [r.input.wire.length]).ops Varint.decoderCap.ops ≤ _
      rw [decode_eq _ fits]
      exact Nat.min_le_left ..
    · split
      · next hit =>
        obtain ⟨xs,seen,small⟩ := sizes.policy hit
        have len := Nat.le_trans small (Nat.min_le_left ..)
        change (BatchMeter.policyWith p.checked p.bill r.input m.input r.input.policy.steps
          t.receipt.initial.decoded).bill.ops ≤ _
        rw [receipt,seen,Option.getD_some,BatchMeter.policyWith,ite_eq_left len]
        exact p.operations_bound xs r.input.control r.input.policy.steps r.input.policy.cells
          r.input.policy.frames r.input.next (BatchPrefix.stageWords xs m.input.words)
          r.input.lookup (fun _ _ => .accept) (by omega) (BatchPrefix.staged _ _)
      · next idle =>
        have none : t.policy.result = none := by
          change t.receipt.initial.report = none
          rw [receipt,Option.not_isSome_iff_eq_none.mp idle]
        have zero : t.policy.bill = BatchMeter.zero := (ok.policy.skipped none).2.1
        rw [zero]
        exact Nat.le_refl _
    · split
      · next hit =>
        obtain ⟨ys,sent,room,_⟩ := sizes.append hit
        refine Nat.le_trans ok.audit.charged ?_
        change (BatchMeter.audit r m.append t.receipt.initial).quote ≤ _
        simp only [receipt,BatchMeter.audit,sent,Option.getD_some,ite_eq_left room]
        change min (BatchAppend.plan.boundAt [ys.length]).ops BatchAppend.cap.ops ≤ _
        rw [audit_eq _ (by omega)]
        exact Nat.min_le_left ..
      · next idle =>
        have none : t.audit.result = none := by
          change t.receipt.reply = none
          rw [receipt,Option.not_isSome_iff_eq_none.mp idle]
        have zero : t.audit.bill = BatchMeter.zero := (ok.audit.skipped none).2.1
        rw [zero]
        exact Nat.le_refl _
  · intro long
    rw [WithPolicy.same_receipt]
    obtain ⟨absent,done,_⟩ := tooLong s m long
    exact ⟨absent,done⟩

end Installed
end Lorenz.Library.Batch
