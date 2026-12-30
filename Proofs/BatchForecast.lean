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
private theorem withOps {need limit : Wasm.Bill} {n : Nat}
    (fit : need.Fits limit) (fresh : need.ops ≤ n) : need.Fits {limit with ops := n} :=
  ⟨fresh,fit.2⟩

private def total (rate : Nat → Nat) (b : Nat) :=
  decode b + rate (maxDecoded b) + audit (maxReport b)

def ops (b : Nat) := decode b + policy (maxDecoded b) + audit (maxReport b)
def Fast.ops (b : Nat) := decode b + fastPolicy (maxDecoded b) + audit (maxReport b)

private theorem total_mono (rate : Nat → Nat)
    (mono : ∀ {a b}, a ≤ b → rate a ≤ rate b) {a b : Nat} (h : a ≤ b) :
    total rate a ≤ total rate b := by
  have words : maxDecoded a ≤ maxDecoded b := by unfold maxDecoded; omega
  have report : maxReport a ≤ maxReport b := by unfold maxReport Batch.maxGroups; omega
  exact Nat.add_le_add (Nat.add_le_add (decode_mono h) (mono words)) (audit_mono report)

theorem ops_mono {a b : Nat} (h : a ≤ b) : ops a ≤ ops b :=
  total_mono policy @policy_mono h

theorem Fast.ops_mono {a b : Nat} (h : a ≤ b) : Fast.ops a ≤ Fast.ops b :=
  total_mono fastPolicy @fastPolicy_mono h

theorem maximum : ops 13104 = 9762063 := by decide
theorem at_policy_limit : ops 2560 = 9150511 := by decide

private def wireOps (n : Nat) := if n ≤ 13104 then decode n else 0

private def policyOps (rate : Nat → Nat) : Option (List Word) → Nat
  | none => 0
  | some xs => if xs.length ≤ 512 then rate xs.length else 0

private def auditOps (d : Nat) : Option (List Word) → Nat
  | none => 0
  | some ys => if d + ys.length ≤ 4096 then audit ys.length else 0

/-- Reprice only attempted invocations from their actual payload lengths.
A denied grant still incurs the quote for its attempted invocation. -/
private def priced (rate : Nat → Nat) (r : Batch.Request) (x : Batch.Receipt) :=
  wireOps r.input.wire.length + policyOps rate x.initial.decoded + auditOps r.audit.length x.initial.sent

def quote (r : Batch.Request) (x : Batch.Receipt) := priced policy r x
def Fast.quote (r : Batch.Request) (x : Batch.Receipt) := priced fastPolicy r x

private theorem price_le (rate : Nat → Nat) (mono : ∀ {a b}, a ≤ b → rate a ≤ rate b)
    (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) : priced rate r (Batch.run r m) ≤ total rate b := by
  have h := Batch.lengths r m wire
  unfold priced total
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
      · exact mono (Nat.le_min.mpr ⟨by assumption,h.decoded seen⟩)
      · exact Nat.zero_le _
  · cases sent : (Batch.run r m).initial.sent with
    | none => exact Nat.zero_le _
    | some ys =>
      simp only [auditOps]
      split
      · exact audit_mono (h.report sent)
      · exact Nat.zero_le _

theorem quote_le (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) : quote r (Batch.run r m) ≤ ops b :=
  price_le policy @policy_mono r m wire

theorem Fast.quote_le (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) {b : Nat}
    (wire : r.input.wire.length ≤ b) : Fast.quote r (Batch.Swap.run r m fuel) ≤ Fast.ops b := by
  rw [BatchMeter.Fast.same_receipt]
  exact price_le fastPolicy @fastPolicy_mono (BatchMeter.Fast.atOriginalRate r m fuel) m wire

/-- Oversize wires never reach the decoder, so the whole guest bill is zero. -/
theorem oversize (r : Batch.Request) (m : Batch.MemoryState) (h : 13104 < r.input.wire.length) :
    let t := BatchMeter.measure r m
    t.bill = BatchMeter.zero ∧ t.quote = 0 ∧ t.calls = 0 := by
  simp only [BatchMeter.measure,BatchMeter.measureWith,BatchMeter.decode,ite_eq_right (Nat.not_le.mpr h)]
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

private theorem quote_using {c : Plugin.Pipeline} {bs : ByteArray}
    (a : Plugin.Pipeline.Certificate c bs {} (some Allowance.spec))
    {cap : Wasm.Bill} (bill : a.bill = cap) (rate : Nat → Nat)
    (eq : ∀ n, n ≤ 512 → ∀ control, (BatchMeter.policyBoundFor a n control).ops = rate n)
    (le : ∀ {n}, n ≤ 512 → rate n ≤ cap.ops)
    (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) :
    let select := BatchMeter.policyWith a bill r.input m.input fuel
    let t := BatchMeter.measureWith r m select
    t.quote = priced rate r t.receipt := by
  have middle (xs : Option (List Word)) :
      (BatchMeter.policyWith a bill r.input m.input fuel xs).quote = policyOps rate xs := by
    cases xs with
    | none => rfl
    | some ys =>
      simp only [BatchMeter.policyWith,policyOps]
      split
      · rename_i h
        change min (BatchMeter.policyBoundFor a ys.length r.input.control).ops cap.ops = _
        rw [eq _ h,Nat.min_eq_left (le h)]
      · rfl
  simp only [BatchMeter.Trace.quote,BatchMeter.measureWith,decoder_quote,middle,audit_quote]
  rfl

theorem quote_eq (r : Batch.Request) (m : Batch.MemoryState) :
    (BatchMeter.measure r m).quote = quote r (Batch.run r m) := by
  rw [← (BatchMeter.checked r m).receipt]
  exact quote_using Allowance.policy.checked Allowance.policy.bill policy
    (by intro n h w; simp only [Allowance.policy]; exact policy_eq n h w)
    (fun h => policy_mono h) r m r.input.policy.steps

theorem Fast.quote_eq (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) :
    (BatchMeter.Fast.measure r m fuel).quote = Fast.quote r (Batch.Swap.run r m fuel) := by
  rw [← (BatchMeter.Fast.checked r m fuel).receipt]
  exact quote_using Allowance.Fast.policy.checked Allowance.Fast.policy.bill fastPolicy
    (by intro n h w; simp only [Allowance.Fast.policy]; exact fastPolicy_eq n h w)
    (fun h => fastPolicy_mono h) r m fuel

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

private theorem skipped {r : Batch.Request} {m : Batch.MemoryState} {t : BatchMeter.Trace}
    {middle limit : Wasm.Bill} {x : Batch.Receipt}
    (ok : BatchMeter.Checked r m t middle limit x)
    (absent : x.initial.report = none) (missing : x.reply = none) :
    t.policy.result = none ∧ t.audit.result = none ∧ t.quote = t.decode.quote := by
  have idle : t.policy.result = none := by
    change t.receipt.initial.report = none
    rw [ok.receipt,absent]
  have finish : t.audit.result = none := by
    change t.receipt.reply = none
    rw [ok.receipt,missing]
  refine ⟨idle,finish,?_⟩
  simp only [BatchMeter.Trace.quote,(ok.policy.skipped idle).2.2,
    (ok.audit.skipped finish).2.2,Nat.add_zero]

/-- A wire beyond the policy's maximum encoded width can incur only
the decoder quote. Both following stages are skipped. -/
theorem decoder_only (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (size : r.input.wire.length = b) (large : 2560 < b) (fit : b ≤ 13104) :
    let t := BatchMeter.measure r m
    t.policy.result = none ∧ t.audit.result = none ∧ t.quote = decode b := by
  subst b
  obtain ⟨absent,missing,_⟩ := Batch.tooLong r m large
  obtain ⟨idle,finish,charge⟩ := skipped (BatchMeter.checked r m) absent missing
  refine ⟨idle,finish,charge.trans ?_⟩
  change (BatchMeter.decode r.input m.input).quote = _
  rw [decoder_quote,wireOps,ite_eq_left fit]

theorem Fast.decoder_only (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) {b : Nat}
    (size : r.input.wire.length = b) (large : 2560 < b) (fit : b ≤ 13104) :
    let t := BatchMeter.Fast.measure r m fuel
    t.policy.result = none ∧ t.audit.result = none ∧ t.quote = decode b := by
  subst b
  obtain ⟨absent,missing,_⟩ := Batch.tooLong (BatchMeter.Fast.atOriginalRate r m fuel) m large
  rw [← BatchMeter.Fast.same_receipt] at absent missing
  obtain ⟨idle,finish,charge⟩ := skipped (BatchMeter.Fast.checked r m fuel) absent missing
  refine ⟨idle,finish,charge.trans ?_⟩
  change (BatchMeter.decode r.input m.input).quote = _
  rw [decoder_quote,wireOps,ite_eq_left fit]

/-- Use the observed byte count before running a guest. The price falls
when the length rules out every downstream invocation. -/
private def estimate (budget : Nat → Nat) (b : Nat) :=
  if b ≤ 2560 then budget b else wireOps b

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

private theorem estimate_le (budget : Nat → Nat)
    (mono : ∀ {a b}, a ≤ b → budget a ≤ budget b)
    (dominates : decode 13104 ≤ budget 2560) {n b : Nat} (wire : n ≤ b) :
    estimate budget n ≤ budget (min b 2560) := by
  unfold estimate wireOps
  split
  · exact mono (Nat.le_min.mpr ⟨wire,by assumption⟩)
  · rw [Nat.min_eq_right (show 2560 ≤ b by omega)]
    split
    · exact Nat.le_trans (decode_mono (show n ≤ 13104 by assumption)) dominates
    · exact Nat.zero_le _

/-- An upper bound on the length still permits shorter wires that run
all three guests. Reserve for those up to the last possible policy call. -/
theorem reserve (r : Batch.Request) (m : Batch.MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) :
    (BatchMeter.measure r m).quote ≤ ops (min b 2560) :=
  Nat.le_trans (observed r m rfl).2 (estimate_le ops @ops_mono (by decide) wire)

/-- A uniform bound for arbitrary wires. Static dimensions are still
per active invocation. -/
theorem bounded (r : Batch.Request) (m : Batch.MemoryState) :
    (BatchMeter.measure r m).bill.Fits {BatchMeter.cap with ops := 9150511} := by
  have ok := BatchMeter.checked r m
  have plan := reserve r m (Nat.le_refl _)
  have peak := ops_mono (Nat.min_le_right r.input.wire.length 2560)
  rw [at_policy_limit] at peak
  exact withOps ok.fits (Nat.le_trans ok.charged (Nat.le_trans plan peak))

namespace Fast

def atLength (b : Nat) := if b ≤ 2560 then ops b else if b ≤ 13104 then decode b else 0

theorem at_policy_limit : ops 2560 = 8101935 := by decide

/-- The cheaper implementation changes the policy quote only when the
policy actually runs. This comparison concerns ceilings, even on denial. -/
def reduction (x : Batch.Receipt) := policyOps (fun n => 4*n*n) x.initial.decoded

private theorem difference (r : Batch.Request) (x : Batch.Receipt) :
    BatchForecast.quote r x = quote r x + reduction x := by
  unfold BatchForecast.quote quote reduction priced
  cases x.initial.decoded with
  | none => rfl
  | some xs =>
    simp only [policyOps]
    split
    · rw [policy_saving]
      omega
    · rfl

/-- When both plans are funded, all three payloads agree. The quote
falls by four operations per possible inner visit. -/
theorem saving (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word)
    (paid : ∀ xs, Batch.Swap.Reaches r m xs →
      Allowance.Funded xs.length r.input.policy.budget ∧ Allowance.Fast.Funded xs.length
        (Plugin.allowance fuel r.input.policy.cells r.input.policy.frames)) :
    (BatchMeter.measure r m).quote =
      (BatchMeter.Fast.measure r m fuel).quote + reduction (Batch.run r m) := by
  rw [BatchForecast.quote_eq,quote_eq,Batch.Swap.replacement r m fuel paid]
  exact difference r _

theorem oversize (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word)
    (h : 13104 < r.input.wire.length) :
    let t := BatchMeter.Fast.measure r m fuel
    t.bill = BatchMeter.zero ∧ t.quote = 0 ∧ t.calls = 0 := by
  simp only [BatchMeter.Fast.measure,BatchMeter.measureWith,BatchMeter.decode,
    ite_eq_right (Nat.not_le.mpr h)]
  exact ⟨rfl,rfl,rfl⟩

/-- The selected image runs at its own grant, including when that grant
would be insufficient for the original. Longer wires rule out the same
two downstream invocations under both policies. -/
theorem observed (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) {b : Nat}
    (size : r.input.wire.length = b) :
    let t := BatchMeter.Fast.measure r m fuel
    t.bill.ops ≤ t.quote ∧ t.quote ≤ atLength b := by
  refine ⟨(BatchMeter.Fast.checked r m fuel).charged,?_⟩
  unfold atLength
  split
  · rw [quote_eq]
    exact quote_le r m fuel (Nat.le_of_eq size)
  · split
    · exact Nat.le_of_eq (decoder_only r m fuel size (by omega) (by assumption)).2.2
    · exact Nat.le_of_eq (oversize r m fuel (by omega)).2.1

theorem reserve (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) {b : Nat}
    (wire : r.input.wire.length ≤ b) :
    (BatchMeter.Fast.measure r m fuel).quote ≤ ops (min b 2560) :=
  Nat.le_trans (observed r m fuel rfl).2 (estimate_le ops @ops_mono (by decide) wire)

/-- The replacement has a smaller ceiling and one more level of control
nesting. Its own checked bill supplies every fixed dimension. -/
theorem bounded (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) :
    (BatchMeter.Fast.measure r m fuel).bill.Fits {BatchMeter.Fast.cap with ops := 8101935} := by
  have ok := BatchMeter.Fast.checked r m fuel
  have plan := reserve r m fuel (Nat.le_refl _)
  have peak := ops_mono (Nat.min_le_right r.input.wire.length 2560)
  rw [at_policy_limit] at peak
  exact withOps ok.fits (Nat.le_trans ok.charged (Nat.le_trans plan peak))

end Fast

/-- Per-length certification for any policy satisfying the public
behavior contract. The Wasm charge can be different even at identical
source prices. -/
structure Meter (p : Allowance.Policy) where
  ops : Nat → Nat
  mono : ∀ {a b : Nat}, a ≤ b → ops a ≤ ops b
  actual : ∀ n, n ≤ 512 → ∀ w, (BatchMeter.policyBoundFor p.checked n w).ops = ops n
  within : ops 512 ≤ p.cap.ops

namespace Meter
variable {p : Allowance.Policy} (u : Meter p)

def ceiling (b : Nat) := total u.ops b

def atLength (b : Nat) := estimate u.ceiling b

theorem observed (r : Batch.Request) (m : Batch.MemoryState) :
    let t := BatchMeter.WithPolicy.measure p r m
    t.bill.ops ≤ t.quote ∧ t.quote ≤ u.atLength r.input.wire.length := by
  have ok := BatchMeter.WithPolicy.checked p r m
  refine ⟨ok.charged,?_⟩
  unfold atLength estimate
  split
  · have eq : (BatchMeter.WithPolicy.measure p r m).quote =
        priced u.ops r (BatchMeter.WithPolicy.measure p r m).receipt :=
      quote_using p.checked p.bill u.ops u.actual (fun h => Nat.le_trans (u.mono h) u.within)
        r m r.input.policy.steps
    rw [eq,ok.receipt,Batch.WithPolicy.same_receipt]
    exact price_le u.ops (fun h => u.mono h) (Batch.WithPolicy.reference p r m) m
      (Nat.le_refl _)
  · next h =>
    obtain ⟨absent,missing,_⟩ := Batch.tooLong (Batch.WithPolicy.reference p r m) m (by
      change 2560 < r.input.wire.length
      omega)
    rw [← Batch.WithPolicy.same_receipt] at absent missing
    obtain ⟨_,_,charge⟩ := skipped ok absent missing
    rw [charge]
    exact Nat.le_of_eq (decoder_quote ..)

/-- A uniform limit also has to cover the largest decoder-only call. -/
theorem reserve (big : decode 13104 ≤ u.ceiling 2560) (b : Nat) :
    u.atLength b ≤ u.ceiling 2560 := by
  have mono : ∀ {a b}, a ≤ b → u.ceiling a ≤ u.ceiling b :=
    fun h => total_mono u.ops (fun x => u.mono x) h
  exact Nat.le_trans (estimate_le u.ceiling mono big (Nat.le_refl b))
    (mono (Nat.min_le_right b 2560))

theorem bounded (big : decode 13104 ≤ u.ceiling 2560) (r : Batch.Request) (m : Batch.MemoryState) :
    (BatchMeter.WithPolicy.measure p r m).bill.Fits
      {BatchMeter.WithPolicy.cap p with ops := u.ceiling 2560} := by
  have ok := BatchMeter.WithPolicy.checked p r m
  have bounds := u.observed r m
  have bound := Nat.le_trans bounds.1 (Nat.le_trans bounds.2 (u.reserve big _))
  exact withOps ok.fits bound

end Meter

end Lorenz.Library.BatchForecast
