import Proofs.BatchSwap

/-!
# Metering one complete batch

Each stage uses its guest's metered byte interpreter. A rejected grant
still runs the guest, whereas a skipped stage uses no guest resources.
The request ceiling uses the actual length at each handoff. Operations
and calls add. All other dimensions, including pages and binary bytes,
are maxima per active invocation. A host keeping several modules or
cached instances can hold more. Host work and storage are outside this
meter.
-/
namespace Lorenz.Library.BatchMeter
open Plugin Scalar
open BatchPrefix (stageWords staged stageBytes bytes_staged)

structure Stage (α : Type) where
  result : Option α
  calls : Nat
  bill : Wasm.Bill
  quote : Nat

def zero : Wasm.Bill := ⟨⟨0,0,0⟩,0,0,0⟩

private def skip : Stage α := ⟨none,0,zero,0⟩

/-- Read the call count before interpreting the owner's packet. Keep
the static dimensions from the submitted module and the dynamic ones
from the executed path. Both the request bound and the deployment
bound hold, so the quote can take the smaller of the two. -/
private def record (fixed : Wasm.Bill) (bound : Wasm.Cost)
    (read : α → β) (spent : α → Nat) (run : Option α × Wasm.Cost) : Stage β :=
  ⟨run.1.map read,(run.1.map spent).getD 0,{fixed with toCost := run.2},
    min bound.ops fixed.ops⟩

structure Stage.Safe (x : Stage α) (cap : Wasm.Bill) (spent : α → Nat) : Prop where
  calls : x.calls = (x.result.map spent).getD 0
  fits : x.bill.Fits cap
  charged : x.bill.ops ≤ x.quote
  bounded : x.quote ≤ cap.ops
  active : x.result ≠ none → x.bill.locals = cap.locals ∧ x.bill.pages = cap.pages ∧
    x.bill.bytes = cap.bytes
  skipped : x.result = none → x.calls = 0 ∧ x.bill = zero ∧ x.quote = 0

private theorem skipped (cap : Wasm.Bill) (spent : α → Nat) :
    skip.Safe cap spent :=
  ⟨rfl,by simp [skip,zero,Wasm.Bill.Fits],Nat.le_refl _,Nat.zero_le _,
    fun h => False.elim (h rfl),fun _ => ⟨rfl,rfl,rfl⟩⟩

private theorem recorded {cap : Wasm.Bill} {bound : Wasm.Cost}
    {read : α → β} {spent : α → Nat} {charge : β → Nat}
    {run : Option α × Wasm.Cost} {out : α} {fee : Wasm.Cost}
    (ran : run = (some out,fee))
    (limit : fee.Le cap.toCost) (per : fee.ops ≤ bound.ops)
    (calls : spent out = charge (read out)) :
    (record cap bound read spent run).Safe cap charge := by
  subst run
  exact ⟨calls,⟨limit.1,limit.2.1,limit.2.2,(cap.refl).2.2.2⟩,
    Nat.le_min.mpr ⟨per,limit.1⟩,Nat.min_le_right ..,
    fun _ => ⟨rfl,rfl,rfl⟩,fun h => nomatch h⟩

/-- The fixed dimensions in each bill come from the exact checked binary. -/
theorem modules :
    Varint.decoder.certificate.deployment = Varint.decoderCap ∧
    Allowance.certificate.bill = Allowance.cap ∧
    BatchAppend.certificate.deployment = BatchAppend.cap :=
  ⟨by kernel_rfl,Allowance.bill,BatchAppend.bill⟩

def decode (r : BatchPrefix.Request) (m : BatchPrefix.Stale) : Stage Outcome :=
  if r.wire.length ≤ 13104 then
    record Varint.decoderCap (Varint.decoder.plan.boundAt [r.wire.length])
      id Outcome.spent (Mixed.invokeMeter Varint.decoder.plan Varint.decoderBytes
        (stageBytes r.wire m.bytes) [BitVec.ofNat 32 r.wire.length]
        r.decode.steps r.decode.cells r.decode.frames r.calls [] (fun _ => true))
  else skip

private theorem decode_exact (r : BatchPrefix.Request) (m : BatchPrefix.Stale) :
    (decode r m).result = BatchPrefix.unpack r m ∧
    (decode r m).Safe Varint.decoderCap Outcome.spent := by
  unfold decode BatchPrefix.unpack
  split
  · obtain ⟨plain,ran,limit⟩ := Varint.checked r.words r.decode.steps r.decode.cells
      r.decode.frames r.calls (stageBytes r.wire m.bytes) (fun _ => true)
      (by rw [r.length]; omega) (fun _ => bytes_staged r m.bytes)
    have per := Varint.decoder.plan.tally_le_boundAt [r.words] [] r.decode.steps
      r.decode.cells r.decode.frames r.calls
    simp only [sizes,List.map_cons,List.map_nil,r.length] at per
    rw [r.length] at plain ran
    constructor
    · rw [ran,plain]
      rfl
    · exact recorded ran ⟨limit.1,limit.2.1,limit.2.2.1⟩ per.1 rfl
  · exact ⟨rfl,skipped ..⟩

section
variable {c : Pipeline} {bs : ByteArray}
    (a : Pipeline.Certificate c bs {} (some Allowance.spec))

def policyBoundFor (n : Nat) (control : Word) : Wasm.Cost :=
  (Allowance.spec.forRequest c [n] [control]).meter {} (a.boundAt [n] [control])

private def query (r : BatchPrefix.Request) (m : BatchPrefix.Stale) (fuel : Word)
    (xs : List Word) :=
  Lookup.invoke Allowance.spec {} a.image bs (stageWords xs m.words)
    [BitVec.ofNat 32 xs.length] fuel r.policy.cells r.policy.frames
    r.next [r.control] r.lookup (fun _ _ => .accept)

/-- Both policies use the same ABI. The certificate determines the
actual image, the request price and the fixed module bill. -/
def policyWith {cap : Wasm.Bill} (_ : a.bill = cap)
    (r : BatchPrefix.Request) (m : BatchPrefix.Stale) (fuel : Word) (decoded : Option (List Word)) : Stage Lookup.Receipt :=
  match decoded with
  | none => skip
  | some xs =>
    if xs.length ≤ 512 then
      record cap (policyBoundFor a xs.length r.control) id Lookup.Receipt.spent
        (query a r m fuel xs)
    else skip

private theorem policy_exact {cap : Wasm.Bill} (bill : a.bill = cap)
    (count : c.readers = 1) (arity : c.params = 1)
    (r : BatchPrefix.Request) (m : BatchPrefix.Stale) (fuel : Word)
    (decoded : Option (List Word)) :
    let x := policyWith a bill r m fuel decoded
    x.result = decoded.bind (fun xs =>
      if xs.length ≤ 512 then (query a r m fuel xs).1 else none) ∧
    x.Safe cap Lookup.Receipt.spent := by
  cases decoded with
  | none => exact ⟨rfl,skipped ..⟩
  | some xs =>
    simp only [policyWith,Option.bind_some]
    split
    · have len : span (sizes [xs]) < 2^32 := by simp [span,sizes]; omega
      obtain ⟨ran,_,fee,limit,_⟩ := Lookup.deployed a [xs] [r.control] fuel r.policy.cells
        r.policy.frames r.next len count.symm arity.symm (stageWords xs m.words) r.lookup
        (fun _ _ => .accept) (fun _ => Allowance.staged a xs _ count (staged xs m.words))
        [r.control] (Or.inr rfl)
      have per := Lookup.request Allowance.spec {} a.toPrepared [xs] [r.control] fuel
        r.policy.cells r.policy.frames r.next r.lookup (fun _ _ => .accept) len
        count.symm arity.symm [r.control] (Or.inr rfl)
      rw [bill] at limit
      refine ⟨?_,recorded ran (fee.trans limit) per.1.1 rfl⟩
      simp only [record,Option.map_id_fun,id_eq]
    · exact ⟨rfl,skipped ..⟩

end

def policyBound (n : Nat) (control : Word) : Wasm.Cost :=
  policyBoundFor Allowance.certificate n control

def policy (r : BatchPrefix.Request) (m : BatchPrefix.Stale)
    (decoded : Option (List Word)) : Stage Lookup.Receipt :=
  policyWith Allowance.certificate Allowance.bill r m r.policy.steps decoded

def Fast.policy (r : BatchPrefix.Request) (m : BatchPrefix.Stale) (fuel : Word)
    (decoded : Option (List Word)) : Stage Lookup.Receipt :=
  policyWith Allowance.Fast.certificate Allowance.Fast.bill r m fuel decoded

def audit (r : Batch.Request) (mem : Memory.Words) (p : BatchPrefix.Receipt) : Stage Batch.Reply :=
  match p.sent with
  | none => skip
  | some xs =>
    if r.audit.length + xs.length ≤ 4096 then
      record BatchAppend.cap (BatchAppend.plan.boundAt [xs.length])
        (BatchAppend.interpret r.audit xs) Outcome.spent
        (BatchAppend.raw r.audit xs r.owner.steps r.owner.cells r.owner.frames
          r.transport.steps r.transport.cells r.transport.frames (Batch.remaining r p)
          (stageWords xs mem) (Batch.accept r xs))
    else skip

private theorem audit_exact (r : Batch.Request) (mem : Memory.Words) (p : BatchPrefix.Receipt) :
    (audit r mem p).result = p.sent.bind (Batch.append r mem p) ∧
    (audit r mem p).Safe BatchAppend.cap BatchAppend.spent := by
  unfold audit
  cases p.sent with
  | none => exact ⟨rfl,skipped ..⟩
  | some xs =>
    simp only [Option.bind_some,Batch.append]
    split
    · obtain ⟨out,fee,ran,_,per,limit,read,paid,_⟩ :=
        BatchAppend.execute r.audit xs r.owner.steps r.owner.cells r.owner.frames
          r.transport.steps r.transport.cells r.transport.frames (Batch.remaining r p)
          (stageWords xs mem) (Batch.accept r xs) (by omega) (by omega) (fun _ => staged xs mem)
      exact ⟨rfl,recorded ran limit per.1 (read.symm ▸ paid)⟩
    · exact ⟨rfl,skipped ..⟩

structure Trace where
  decode : Stage Outcome
  policy : Stage Lookup.Receipt
  audit : Stage Batch.Reply

def measureWith (r : Batch.Request) (m : Batch.MemoryState)
    (select : Option (List Word) → Stage Lookup.Receipt) : Trace :=
  let a := decode r.input m.input
  let b := select (a.result.bind BatchPrefix.receive)
  ⟨a,b,audit r m.append ⟨a.result,b.result⟩⟩

def measure (r : Batch.Request) (m : Batch.MemoryState) : Trace :=
  measureWith r m (policy r.input m.input)

def Fast.measure (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) : Trace :=
  measureWith r m (Fast.policy r.input m.input fuel)

def Trace.receipt (t : Trace) : Batch.Receipt :=
  ⟨⟨t.decode.result,t.policy.result⟩,t.audit.result⟩

def Trace.calls (t : Trace) := t.decode.calls + t.policy.calls + t.audit.calls
def Trace.quote (t : Trace) := t.decode.quote + t.policy.quote + t.audit.quote

def combine (a b : Wasm.Bill) : Wasm.Bill :=
  ⟨⟨a.ops + b.ops,max a.stack b.stack,max a.control b.control⟩,
    max a.locals b.locals,max a.pages b.pages,max a.bytes b.bytes⟩

private theorem combine_fits {a b x y : Wasm.Bill} (left : a.Fits x) (right : b.Fits y) :
    (combine a b).Fits (combine x y) := by
  have mono {a b x y : Nat} (h : a ≤ x) (k : b ≤ y) : max a b ≤ max x y := by omega
  obtain ⟨o,s,c,l,p,b⟩ := left
  obtain ⟨o',s',c',l',p',b'⟩ := right
  exact ⟨Nat.add_le_add o o',mono s s',mono c c',
    mono l l',mono p p',mono b b'⟩

def Trace.bill (t : Trace) := combine (combine t.decode.bill t.policy.bill) t.audit.bill

def cap : Wasm.Bill := ⟨⟨760081 + 8983956 + 94570,10,7⟩,27,1,1467⟩

structure Checked (r : Batch.Request) (m : Batch.MemoryState) (t : Trace)
    (middle : Wasm.Bill := Allowance.cap) (limit : Wasm.Bill := cap)
    (answer : Batch.Receipt := Batch.run r m) : Prop where
  receipt : t.receipt = answer
  calls : t.calls = answer.spent
  credits : t.calls ≤ r.input.calls.toNat ∧ t.calls ≤ 259
  decode : t.decode.Safe Varint.decoderCap Outcome.spent
  policy : t.policy.Safe middle Lookup.Receipt.spent
  audit : t.audit.Safe BatchAppend.cap BatchAppend.spent
  charged : t.bill.ops ≤ t.quote
  bounded : t.quote ≤ limit.ops
  fits : t.bill.Fits limit

private theorem schedule (r : Batch.Request) (m : Batch.MemoryState) (middle : Wasm.Bill)
    (select : Option (List Word) → Stage Lookup.Receipt)
    (ask : List Word → Option Lookup.Receipt)
    (policy_ok : ∀ decoded, (select decoded).result = decoded.bind ask ∧
      (select decoded).Safe middle Lookup.Receipt.spent)
    (credits : let x := Batch.finish r m (BatchPrefix.runWith r.input m.input ask)
      x.spent ≤ r.input.calls.toNat ∧ x.spent ≤ 259) :
    Checked r m (measureWith r m select) middle
      (combine (combine Varint.decoderCap middle) BatchAppend.cap)
      (Batch.finish r m (BatchPrefix.runWith r.input m.input ask)) := by
  let a := decode r.input m.input
  let b := select (a.result.bind BatchPrefix.receive)
  let p : BatchPrefix.Receipt := ⟨a.result,b.result⟩
  let c := audit r m.append p
  obtain ⟨ra,ha⟩ := decode_exact r.input m.input
  obtain ⟨rb,hb⟩ := policy_ok (a.result.bind BatchPrefix.receive)
  obtain ⟨rc,hc⟩ := audit_exact r m.append p
  have initial : p = BatchPrefix.runWith r.input m.input ask := by
    change BatchPrefix.Receipt.mk a.result b.result = _
    rw [rb,ra]
    rfl
  let answer := Batch.finish r m (BatchPrefix.runWith r.input m.input ask)
  have result : (measureWith r m select).receipt = answer := by
    change Batch.Receipt.mk p c.result = _
    rw [rc,initial]
    rfl
  have spent : (measureWith r m select).calls = answer.spent := by
    rw [← result]
    change a.calls + b.calls + c.calls = _
    rw [ha.calls,hb.calls,hc.calls]
    rfl
  exact ⟨result,spent,spent.symm ▸ credits,ha,hb,hc,
    Nat.add_le_add (Nat.add_le_add ha.charged hb.charged) hc.charged,
    Nat.add_le_add (Nat.add_le_add ha.bounded hb.bounded) hc.bounded,
    combine_fits (combine_fits ha.fits hb.fits) hc.fits⟩

/-- Status, packets, lookup log and spent credits agree with the compiled
schedule. The sum of the checked request bounds covers the measured
operations, including those on interrupted and denied paths. -/
theorem checked (r : Batch.Request) (m : Batch.MemoryState) : Checked r m (measure r m) := by
  obtain ⟨_,_,_,_,_,_,count,arity,_⟩ := Allowance.signature
  exact schedule r m Allowance.cap (policy r.input m.input) (BatchPrefix.query r.input m.input)
    (policy_exact Allowance.certificate Allowance.bill count arity r.input m.input
      r.input.policy.steps) (Batch.conserved r m)

namespace Fast

/-- Translate a step grant only to reuse the established *receipt* laws.
The meter always runs the selected byte image with its own grant. -/
private def originalSteps (n : Nat) (fuel : Word) :=
  BitVec.ofNat 32 (min (2^32-1) (fuel.toNat + 8*n*n))

private theorem same_gate (n : Nat) (h : n ≤ 512) (fuel cells frames : Word) :
    Allowance.Funded n (allowance (originalSteps n fuel) cells frames) ↔
      Allowance.Fast.Funded n (allowance fuel cells frames) := by
  have := Nat.mul_le_mul h h
  have word : min (2^32-1) (fuel.toNat + 8*n*n) < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)
  have value : (originalSteps n fuel).toNat = min (2^32-1) (fuel.toNat + 8*n*n) := by
    rw [originalSteps,BitVec.toNat_ofNat,Nat.mod_eq_of_lt word]
  simp only [Allowance.Funded,Allowance.Fast.Funded,allowance,value,
    Nat.mul_add,Nat.mul_left_comm n 13 n,
    Nat.mul_left_comm n 21 n,Nat.mul_assoc]
  omega

def atOriginalRate (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) : Batch.Request :=
  let payload := (BatchPrefix.unpack r.input m.input).bind BatchPrefix.receive
  let n := (payload.getD []).length
  {r with input := {r.input with policy := {r.input.policy with steps := originalSteps n fuel}}}

private theorem same_policy (b : BatchPrefix.Request) (m : BatchPrefix.Stale)
    (fuel : Word) (ys : Option (List Word)) :
    ys.bind (Batch.Swap.query b m fuel) =
      ys.bind (BatchPrefix.query
        {b with policy := {b.policy with steps := originalSteps (ys.getD []).length fuel}} m) := by
  cases ys with
  | none => simp only [Option.bind_none]
  | some xs =>
    simp only [Option.bind_some,Option.getD_some,Batch.Swap.query,BatchPrefix.query]
    by_cases h : xs.length ≤ 512
    · have len : xs.length < 2^32 := by omega
      simp only [ite_eq_left h,Allowance.Fast.receipt _ _ _ _ _ _ _ _ _ len
        (fun _ => staged xs m.words), Allowance.receipt _ _ _ _ _ _ _ _ _ len
        (fun _ => staged xs m.words),Allowance.Fast.decision,Allowance.decision,
        same_gate xs.length h]
      rfl
    · simp only [ite_eq_right h]

/-- Pricing exactly the decoded payload at the original step rate
gives the same grant decision in both directions, even if both deny.
The wire, cells, credits, host and owner parameters stay fixed. -/
theorem same_receipt (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) :
    Batch.Swap.run r m fuel = Batch.run (atOriginalRate r m fuel) m := by
  apply congrArg (Batch.finish r m)
  exact congrArg (BatchPrefix.Receipt.mk (BatchPrefix.unpack r.input m.input))
    (same_policy r.input m.input fuel
      ((BatchPrefix.unpack r.input m.input).bind BatchPrefix.receive))

def cap := combine (combine Varint.decoderCap Allowance.Fast.cap) BatchAppend.cap

/-- The three stages include the actual replacement image and its own
step grant. The receipt comparison only supplies the shared credit law. -/
theorem checked (r : Batch.Request) (m : Batch.MemoryState) (fuel : Word) :
    Checked r m (measure r m fuel) Allowance.Fast.cap cap (Batch.Swap.run r m fuel) := by
  obtain ⟨_,_,_,_,_,count,arity,_⟩ := Allowance.Fast.signature
  have credit : (Batch.Swap.run r m fuel).spent ≤ r.input.calls.toNat ∧
      (Batch.Swap.run r m fuel).spent ≤ 259 := by
    rw [same_receipt]
    exact Batch.conserved (atOriginalRate r m fuel) m
  exact schedule r m Allowance.Fast.cap (policy r.input m.input fuel)
    (Batch.Swap.query r.input m.input fuel)
    (policy_exact Allowance.Fast.certificate Allowance.Fast.bill count arity
      r.input m.input fuel) credit

end Fast

end Lorenz.Library.BatchMeter
