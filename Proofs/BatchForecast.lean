import Proofs.BatchMeter
import Proofs.BatchOperations
import Proofs.BatchBudget

/-!
# Forecasting guest operations before decoding the wire

The policy accepts at most 512 decoded words. A complete payment
consumes two words, so the three-word report for each distinct payee
occupies at most 768 words. Canonical varints use at most five bytes
per word. Thus a wire longer than 2560 bytes cannot reach the policy,
which further limits the combined work of the three guests.
-/
namespace Lorenz.Library.BatchForecast
open Scalar BatchOperations
open Batch (maxDecoded maxReport)

/-- Reserve before inspecting the input or learning any intermediate lengths. -/
def ops (b : Nat) := decode b + policy (maxDecoded b) + audit (maxReport b)

theorem ops_mono {a b : Nat} (h : a ≤ b) : ops a ≤ ops b := by
  have words : maxDecoded a ≤ maxDecoded b := by unfold maxDecoded; omega
  have report : maxReport a ≤ maxReport b := by unfold maxReport Batch.maxGroups; omega
  exact Nat.add_le_add (Nat.add_le_add (decode_mono h) (policy_mono words)) (audit_mono report)

theorem maximum : ops 13104 = 9762063 := by decide
theorem at_policy_limit : ops 2560 = 9150511 := by decide

private def wireOps (n : Nat) := if n ≤ 13104 then decode n else 0

private def policyOps : Option (List Word) → Nat
  | none => 0
  | some xs => if xs.length ≤ 512 then policy xs.length else 0

private def auditOps (d : Nat) : Option (List Word) → Nat
  | none => 0
  | some ys => if d + ys.length ≤ 4096 then audit ys.length else 0

/-- Reprice only attempted invocations from their actual payload lengths.
A denied grant still incurs the quote for its attempted invocation. -/
def quote (r : Batch.Request) (x : Batch.Receipt) :=
  wireOps r.input.wire.length + policyOps x.initial.decoded + auditOps r.audit.length x.initial.sent

theorem quote_le (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) : quote r (Batch.run r m) ≤ ops b := by
  have h := Batch.lengths r m wire
  unfold quote ops
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · unfold wireOps
    split
    · exact decode_mono wire
    · exact Nat.zero_le _
  · cases seen : (Batch.run r m).initial.decoded with
    | none => exact Nat.zero_le _
    | some xs =>
      simp only [policyOps]
      split
      · exact policy_mono (Nat.le_min.mpr ⟨by assumption,h.decoded seen⟩)
      · exact Nat.zero_le _
  · cases sent : (Batch.run r m).initial.sent with
    | none => exact Nat.zero_le _
    | some ys =>
      simp only [auditOps]
      split
      · exact audit_mono (h.report sent)
      · exact Nat.zero_le _

/-- Oversize wires never reach the decoder, so the whole guest bill is zero. -/
theorem oversize (r : Batch.Request) (m : Batch.MemoryState) (h : 13104 < r.input.wire.length) :
    let t := BatchMeter.measure r m
    t.bill = BatchMeter.zero ∧ t.quote = 0 ∧ t.calls = 0 := by
  simp only [BatchMeter.measure,BatchMeter.decode,ite_eq_right (Nat.not_le.mpr h)]
  exact ⟨rfl,rfl,rfl⟩

private theorem decoder_quote (r : BatchPrefix.Request) (m : BatchPrefix.Stale) :
    (BatchMeter.decode r m).quote = wireOps r.wire.length := by
  unfold BatchMeter.decode wireOps
  split
  · rename_i h
    change min (Varint.decoder.plan.boundAt [r.wire.length]).ops Varint.decoderCap.ops = _
    rw [decode_eq _ h]
    exact Nat.min_eq_left (decode_mono h)
  · rfl

private theorem policy_quote (r : BatchPrefix.Request) (m : BatchPrefix.Stale)
    (xs : Option (List Word)) :
    (BatchMeter.policy r m xs).quote = policyOps xs := by
  cases xs with
  | none => rfl
  | some ys =>
    simp only [BatchMeter.policy,policyOps]
    split
    · rename_i h
      change min (BatchMeter.policyBound ys.length r.control).ops Allowance.cap.ops = _
      rw [BatchMeter.policyBound,policy_eq _ h]
      exact Nat.min_eq_left (policy_mono h)
    · rfl

private theorem audit_quote (r : Batch.Request) (mem : Plugin.Memory.Words)
    (p : BatchPrefix.Receipt) :
    (BatchMeter.audit r mem p).quote = auditOps r.audit.length p.sent := by
  unfold BatchMeter.audit
  cases p.sent with
  | none => rfl
  | some ys =>
    simp only [auditOps]
    split
    · have h : ys.length ≤ 4096 := by omega
      change min (BatchAppend.plan.boundAt [ys.length]).ops BatchAppend.cap.ops = _
      rw [audit_eq _ h]
      exact Nat.min_eq_left (audit_mono h)
    · rfl

theorem quote_eq (r : Batch.Request) (m : Batch.MemoryState) :
    (BatchMeter.measure r m).quote = quote r (Batch.run r m) := by
  rw [← (BatchMeter.checked r m).receipt]
  simp only [BatchMeter.Trace.quote,BatchMeter.measure,decoder_quote,policy_quote,audit_quote]
  rfl

/-- Every grant, memory and host response is allowed. Even a failed
lookup or a declined audit is included in the measured guest work. -/
theorem checked (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) (fit : b ≤ 13104) :
    let t := BatchMeter.measure r m
    t.bill.ops ≤ t.quote ∧ t.quote ≤ ops b ∧ ops b ≤ 9762063 := by
  refine ⟨(BatchMeter.checked r m).charged,?_,?_⟩
  · rw [quote_eq]
    exact quote_le r m wire
  · exact Nat.le_trans (ops_mono fit) (Nat.le_of_eq maximum)

/-- A wire beyond the policy's maximum encoded width can incur only
the decoder quote. Both following stages are skipped. -/
theorem decoder_only (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (size : r.input.wire.length = b) (large : 2560 < b) (fit : b ≤ 13104) :
    let t := BatchMeter.measure r m
    t.policy.result = none ∧ t.audit.result = none ∧ t.quote = decode b := by
  subst b
  obtain ⟨absent,missing,_⟩ := Batch.tooLong r m large
  have ok := BatchMeter.checked r m
  have idle : (BatchMeter.measure r m).policy.result = none := by
    change (BatchMeter.measure r m).receipt.initial.report = none
    rw [ok.receipt,absent]
  have skipped : (BatchMeter.measure r m).audit.result = none := by
    change (BatchMeter.measure r m).receipt.reply = none
    rw [ok.receipt,missing]
  refine ⟨idle,skipped,?_⟩
  rw [BatchMeter.Trace.quote,(ok.policy.skipped idle).2.2,(ok.audit.skipped skipped).2.2]
  change (BatchMeter.decode r.input m.input).quote = _
  rw [decoder_quote,wireOps,ite_eq_left fit]

/-- Use the observed byte count before running a guest. The price falls
when the length rules out every downstream invocation. -/
def atLength (b : Nat) := if b ≤ 2560 then ops b else if b ≤ 13104 then decode b else 0

theorem observed (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (size : r.input.wire.length = b) :
    let t := BatchMeter.measure r m
    t.bill.ops ≤ t.quote ∧ t.quote ≤ atLength b := by
  refine ⟨(BatchMeter.checked r m).charged,?_⟩
  unfold atLength
  split
  · rw [quote_eq]
    exact quote_le r m (Nat.le_of_eq size)
  · split
    · exact Nat.le_of_eq (decoder_only r m size (by omega) (by assumption)).2.2
    · exact Nat.le_of_eq (oversize r m (by omega)).2.1

/-- An upper bound on the length still permits shorter wires that run
all three guests. Reserve for those up to the last possible policy call. -/
theorem reserve (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) :
    (BatchMeter.measure r m).quote ≤ ops (min b 2560) := by
  refine Nat.le_trans (observed r m rfl).2 ?_
  unfold atLength
  split
  · exact ops_mono (Nat.le_min.mpr ⟨wire,by assumption⟩)
  · rw [Nat.min_eq_right (show 2560 ≤ b by omega)]
    split
    · exact Nat.le_trans (decode_mono (show r.input.wire.length ≤ 13104 by assumption)) (by decide)
    · exact Nat.zero_le _

/-- A uniform bound for arbitrary wires. Static dimensions are still
per active invocation. -/
theorem bounded (r : Batch.Request) (m : Batch.MemoryState) :
    (BatchMeter.measure r m).bill.Fits {BatchMeter.cap with ops := 9150511} := by
  have ok := BatchMeter.checked r m
  have plan := reserve r m (Nat.le_refl _)
  have peak := ops_mono (Nat.min_le_right r.input.wire.length 2560)
  rw [at_policy_limit] at peak
  exact ⟨Nat.le_trans ok.charged (Nat.le_trans plan peak),ok.fits.2⟩

end Lorenz.Library.BatchForecast
