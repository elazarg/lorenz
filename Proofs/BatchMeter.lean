import Proofs.Batch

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

def policyBound (n : Nat) (control : Word) : Wasm.Cost :=
  (Allowance.spec.forRequest Allowance.pipeline [n] [control]).meter {}
    (Allowance.certificate.boundAt [n] [control])

def policy (r : BatchPrefix.Request) (m : BatchPrefix.Stale)
    (decoded : Option (List Word)) : Stage Lookup.Receipt :=
  match decoded with
  | none => skip
  | some xs =>
    if xs.length ≤ 512 then
      record Allowance.cap (policyBound xs.length r.control) id Lookup.Receipt.spent
        (Lookup.invoke Allowance.spec {} Allowance.plan Allowance.bytes (stageWords xs m.words)
          [BitVec.ofNat 32 xs.length] r.policy.steps r.policy.cells r.policy.frames
          r.next [r.control] r.lookup (fun _ _ => .accept))
    else skip

private theorem policy_exact (r : BatchPrefix.Request) (m : BatchPrefix.Stale)
    (decoded : Option (List Word)) :
    (policy r m decoded).result = decoded.bind (BatchPrefix.query r m) ∧
    (policy r m decoded).Safe Allowance.cap Lookup.Receipt.spent := by
  cases decoded with
  | none => exact ⟨rfl,skipped ..⟩
  | some xs =>
    simp only [policy,Option.bind_some,BatchPrefix.query]
    split
    · have len : xs.length < 2^32 := by omega
      obtain ⟨ran,_,limit,_⟩ := Allowance.execute xs r.control r.policy.steps r.policy.cells
        r.policy.frames r.next (stageWords xs m.words) r.lookup (fun _ _ => .accept)
        len (fun _ => staged xs m.words)
      obtain ⟨_,_,_,_,_,_,count,arity,_⟩ := Allowance.signature
      have per := Lookup.request Allowance.spec {} Allowance.certificate.toPrepared [xs]
        [r.control] r.policy.steps r.policy.cells r.policy.frames r.next r.lookup
        (fun _ _ => .accept) (by simpa [span,sizes]) count.symm arity.symm [r.control] (Or.inr rfl)
      simp only [sizes,List.map_cons,List.map_nil,Allowance.outcome] at per
      refine ⟨?_,recorded ran limit per.1.1 rfl⟩
      simp only [record,Option.map_id_fun,id_eq,Allowance.invoke]
    · exact ⟨rfl,skipped ..⟩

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

def measure (r : Batch.Request) (m : Batch.MemoryState) : Trace :=
  let a := decode r.input m.input
  let b := policy r.input m.input (a.result.bind BatchPrefix.receive)
  ⟨a,b,audit r m.append ⟨a.result,b.result⟩⟩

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

structure Checked (r : Batch.Request) (m : Batch.MemoryState) (t : Trace) : Prop where
  receipt : t.receipt = Batch.run r m
  calls : t.calls = (Batch.run r m).spent
  credits : t.calls ≤ r.input.calls.toNat ∧ t.calls ≤ 259
  decode : t.decode.Safe Varint.decoderCap Outcome.spent
  policy : t.policy.Safe Allowance.cap Lookup.Receipt.spent
  audit : t.audit.Safe BatchAppend.cap BatchAppend.spent
  charged : t.bill.ops ≤ t.quote
  bounded : t.quote ≤ cap.ops
  fits : t.bill.Fits cap

/-- Status, packets, lookup log and spent credits agree with the compiled
schedule. The sum of the checked request bounds covers the measured
operations, including those on interrupted and denied paths. -/
theorem checked (r : Batch.Request) (m : Batch.MemoryState) : Checked r m (measure r m) := by
  let a := decode r.input m.input
  let b := policy r.input m.input (a.result.bind BatchPrefix.receive)
  let p : BatchPrefix.Receipt := ⟨a.result,b.result⟩
  let c := audit r m.append p
  obtain ⟨ra,ha⟩ := decode_exact r.input m.input
  obtain ⟨rb,hb⟩ := policy_exact r.input m.input (a.result.bind BatchPrefix.receive)
  obtain ⟨rc,hc⟩ := audit_exact r m.append p
  have initial : p = BatchPrefix.run r.input m.input := by
    change BatchPrefix.Receipt.mk a.result b.result = _
    rw [rb,ra]
    rfl
  have result : (measure r m).receipt = Batch.run r m := by
    change Batch.Receipt.mk p c.result = _
    rw [rc,initial]
    rfl
  have spent : (measure r m).calls = (Batch.run r m).spent := by
    rw [← result]
    change a.calls + b.calls + c.calls = _
    rw [ha.calls,hb.calls,hc.calls]
    rfl
  exact ⟨result,spent,spent.symm ▸ Batch.conserved r m,ha,hb,hc,
    Nat.add_le_add (Nat.add_le_add ha.charged hb.charged) hc.charged,
    Nat.add_le_add (Nat.add_le_add ha.bounded hb.bounded) hc.bounded,
    combine_fits (combine_fits ha.fits hb.fits) hc.fits⟩

end Lorenz.Library.BatchMeter
