import Proofs.Alarms
import Lorenz.Plugin.Delivery.Source
import Lorenz.Plugin.Delivery.Pipeline

/-!
# Alarm packets with two ordered destinations

The same alarm pass runs once. Only an explicit primary refusal and a
second call credit allow the host to see the packet at the backup port.
-/
namespace Lorenz.Library.AlarmFallback
open Plugin Scalar
open Delivery (Host Receipt)
open Alarms (limit packet hits)

def source : Named.Source :=
  ⟨"alarm-fallback.lor", [
    ("alarms.lorlib", include_str "../examples/plugins/alarms.lorlib"),
    ("alarm-fallback.lor", include_str "../examples/plugins/alarm-fallback.lor")]⟩

def client := (source.program? (P := fun _ => Delivery.Client) Delivery.parse).get
  (by decide +kernel)

def ports : Ports := ⟨"primary",["backup"]⟩

abbrev pipeline := Delivery.raisePipeline ports.reserve Alarms.pipeline

/-- The resolved client changes only the destinations of the original alarm pass. -/
theorem parsed : client.parsed = ⟨.inr Alarms.pipeline,ports⟩ := by kernel_rfl

theorem priced : client.parsed.priced = .inr pipeline := by rw [parsed]; rfl

def cap : Wasm.Bill := ⟨⟨1120633,7,5⟩,29,1,646⟩

def bytes : ByteArray := ⟨⟨[
  0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00,0x01,0x1d,0x03,0x60,0x02,0x7f,0x7f,0x01,
  0x7f,0x60,0x07,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x01,0x7f,0x60,0x07,0x7f,0x7f,
  0x7f,0x7f,0x7f,0x7f,0x7f,0x01,0x7f,0x02,0x22,0x02,0x06,0x6c,0x6f,0x72,0x65,0x6e,
  0x7a,0x07,0x70,0x72,0x69,0x6d,0x61,0x72,0x79,0x00,0x00,0x06,0x6c,0x6f,0x72,0x65,
  0x6e,0x7a,0x06,0x62,0x61,0x63,0x6b,0x75,0x70,0x00,0x00,0x03,0x03,0x02,0x01,0x02,
  0x05,0x04,0x01,0x01,0x01,0x01,0x06,0x08,0x01,0x7f,0x00,0x41,0x80,0xf8,0x03,0x0b,
  0x07,0x1a,0x03,0x03,0x72,0x75,0x6e,0x00,0x02,0x06,0x6d,0x65,0x6d,0x6f,0x72,0x79,
  0x02,0x00,0x07,0x73,0x63,0x72,0x61,0x74,0x63,0x68,0x03,0x00,0x0a,0x87,0x04,0x02,
  0x62,0x01,0x01,0x7f,0x20,0x00,0x41,0x80,0xfe,0x00,0x4b,0x20,0x00,0x41,0x80,0xfe,
  0x00,0x4b,0x72,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x01,0x41,0x1d,0x20,0x00,0x6c,
  0x41,0xa0,0x1e,0x6a,0x41,0x04,0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x02,
  0x20,0x00,0x41,0x80,0x02,0x20,0x06,0x49,0x04,0x7f,0x41,0x80,0x02,0x05,0x20,0x06,
  0x0b,0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x03,0x45,0x04,0x40,0x41,0x00,
  0x0f,0x0b,0x20,0x00,0x20,0x01,0x20,0x02,0x20,0x03,0x20,0x04,0x20,0x05,0x20,0x06,
  0x10,0x03,0x0b,0xa1,0x03,0x01,0x0e,0x7f,0x20,0x06,0x41,0x80,0x02,0x20,0x06,0x41,
  0x80,0x02,0x4d,0x1b,0x21,0x08,0x41,0x00,0x21,0x09,0x41,0x00,0x21,0x13,0x02,0x40,
  0x03,0x40,0x20,0x13,0x20,0x00,0x4f,0x0d,0x01,0x20,0x13,0x41,0x02,0x74,0x28,0x02,
  0x00,0x21,0x0a,0x20,0x0a,0x20,0x05,0x4f,0x04,0x40,0x20,0x09,0x41,0x01,0x6a,0x21,
  0x09,0x05,0x0b,0x20,0x13,0x41,0x01,0x6a,0x21,0x13,0x0c,0x00,0x0b,0x0b,0x20,0x09,
  0x20,0x08,0x4f,0x21,0x0b,0x41,0x00,0x21,0x0c,0x20,0x06,0x41,0x80,0x02,0x20,0x06,
  0x41,0x80,0x02,0x4d,0x1b,0x21,0x0d,0x41,0x80,0x02,0x20,0x0d,0x41,0x80,0x02,0x20,
  0x0d,0x49,0x1b,0x21,0x13,0x02,0x40,0x03,0x40,0x20,0x13,0x45,0x0d,0x01,0x20,0x13,
  0x41,0x01,0x6b,0x22,0x13,0x21,0x0d,0x20,0x0c,0x04,0x40,0x20,0x0b,0x04,0x40,0x20,
  0x11,0x41,0x02,0x74,0x20,0x09,0x36,0x02,0x80,0xf8,0x03,0x20,0x11,0x41,0x01,0x6a,
  0x21,0x11,0x0c,0x03,0x05,0x20,0x0c,0x20,0x09,0x4d,0x04,0x40,0x20,0x11,0x41,0x02,
  0x74,0x41,0x00,0x36,0x02,0x80,0xf8,0x03,0x20,0x11,0x41,0x01,0x6a,0x21,0x11,0x05,
  0x0c,0x04,0x0b,0x0b,0x05,0x20,0x11,0x41,0x02,0x74,0x20,0x0b,0x36,0x02,0x80,0xf8,
  0x03,0x20,0x11,0x41,0x01,0x6a,0x21,0x11,0x0b,0x20,0x0c,0x41,0x01,0x6a,0x21,0x0c,
  0x0c,0x00,0x0b,0x0b,0x20,0x0b,0x04,0x40,0x05,0x41,0x00,0x21,0x0c,0x41,0x01,0x21,
  0x0e,0x41,0x00,0x21,0x0f,0x41,0x00,0x21,0x13,0x02,0x40,0x03,0x40,0x20,0x13,0x20,
  0x00,0x4f,0x0d,0x01,0x20,0x13,0x41,0x02,0x74,0x28,0x02,0x00,0x21,0x0a,0x20,0x0a,
  0x20,0x05,0x4f,0x04,0x40,0x20,0x0e,0x22,0x14,0x20,0x12,0x4f,0x20,0x14,0x20,0x11,
  0x49,0x71,0x04,0x40,0x20,0x14,0x41,0x02,0x74,0x28,0x02,0x80,0xf8,0x03,0x21,0x10,
  0x20,0x14,0x41,0x02,0x74,0x20,0x0c,0x36,0x02,0x80,0xf8,0x03,0x41,0x01,0x21,0x0f,
  0x05,0x41,0x00,0x21,0x0f,0x0b,0x20,0x0e,0x41,0x01,0x6a,0x21,0x0e,0x05,0x0b,0x20,
  0x0c,0x41,0x01,0x6a,0x21,0x0c,0x20,0x13,0x41,0x01,0x6a,0x21,0x13,0x0c,0x00,0x0b,
  0x0b,0x0b,0x20,0x08,0x41,0x02,0x4f,0x21,0x07,0x20,0x07,0x45,0x04,0x40,0x41,0x01,
  0x0f,0x0b,0x20,0x04,0x45,0x04,0x40,0x41,0x02,0x0f,0x0b,0x41,0x80,0xf8,0x03,0x20,
  0x11,0x10,0x00,0x04,0x40,0x41,0x04,0x0f,0x0b,0x20,0x04,0x41,0x02,0x49,0x04,0x40,
  0x41,0x02,0x0f,0x0b,0x41,0x80,0xf8,0x03,0x20,0x11,0x10,0x01,0x04,0x40,0x41,0x04,
  0x0f,0x0b,0x41,0x03,0x0f,0x0b]⟩⟩

/-- The lowering hint selects a proved implementation. The byte reader
still checks both imports, their order, the wrapper and the whole helper. -/
private def check? : Option {c : Pipeline.Certificate pipeline bytes ports // c.bill = cap} := do
  let code ← Pipeline.lowerUsing pipeline [prepareCountdown]
  let plan ← (Pipeline.prepare code).toOption
  let c ← (Pipeline.certifyPorts ports plan bytes).toOption
  if h : c.bill = cap then some ⟨c,h⟩ else none

def deployed := check?.get (by decide +kernel)
abbrev certificate := deployed.val
abbrev plan := certificate.image

theorem bill : certificate.bill = cap := deployed.property

theorem layout :
    plan.gate.pages = 1 ∧ plan.first.scratch = 16128 ∧ plan.route = .last plan.route.start := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

abbrev Funded (n : Nat) (slots : Word) (b : Budget) : Prop :=
  n ≤ 16128 ∧ 29*n + 3876 ≤ b.steps ∧ n + limit slots ≤ b.cells ∧ 1 ≤ b.frames

theorem price (n : Nat) (floor slots : Word) :
    pipeline.quote [n] [floor,slots] = ⟨29*n + 3876,n + min slots.toNat 256,1⟩ := by
  rw [pipeline,Delivery.quote_pipeline,Alarms.price]
  rfl

theorem admitted (n : Nat) (floor slots : Word) (b : Budget) :
    pipeline.admitted [n] [floor,slots] b = true ↔ Funded n slots b := by
  rw [pipeline,Delivery.admitted_pipeline,Alarms.admitted,Alarms.price]
  change Alarms.Funded n slots b ∧ 29*n + 3874 + 2 ≤ b.steps ↔ _
  unfold Funded Alarms.Funded
  omega

def decision (xs : List Word) (floor slots : Word) (b : Budget) : Publication :=
  if Funded xs.length slots b then
    if 2 ≤ limit slots then .offer (packet xs floor slots) else .invalid
  else .denied

theorem publication (xs : List Word) (floor slots : Word) (b : Budget) :
    pipeline.publication [xs] [floor,slots] b = decision xs floor slots b := by
  simp only [Pipeline.publication,sizes,List.map_cons,List.map_nil,admitted,decision]
  split
  · rename_i paid
    have small := Nat.lt_of_le_of_lt paid.1 (by decide : 16128 < 2^32)
    rw [pipeline,Delivery.offer_pipeline,Alarms.offer xs floor slots small]
    split <;> rfl
  · rfl

/-- The packet and all initialized positions are shared by both attempts. -/
def access (xs : List Word) (floor slots : Word) : Pipeline.Watch :=
  [Memory.regions plan.first [xs.length] (Alarms.used xs floor slots)]

private theorem watched (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    pipeline.watch plan [xs] [floor,slots] = access xs floor slots := by
  rw [pipeline,Alarms.signature.1,Delivery.raisePipeline,Pipeline.watch,Pipeline.regions,
    Delivery.pass_entry,Alarms.peak xs floor slots small]
  simp only [List.map_cons,List.map_nil,Pipeline.Region.access,access,Alarms.used,sizes,
    Pipeline.Image.first]

private theorem shape : pipeline.readers = 1 ∧ pipeline.params = 2 := by
  have unchanged (c : Pipeline) :
      (Delivery.raisePipeline ports.reserve c).readers = c.readers ∧
      (Delivery.raisePipeline ports.reserve c).params = c.params := by
    cases c <;> exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,count,arity,_⟩ := Alarms.signature
  rw [pipeline,(unchanged _).1,(unchanged _).2]
  exact ⟨count,arity⟩

def result (xs : List Word) (floor slots : Word) (b : Budget) (calls : Nat) (host : Host) :=
  Delivery.finish ports (decision xs floor slots b) calls host

/-- Publication adds steps to a single pass. Even a second attempt needs
neither another buffer nor another frame. -/
theorem usage (xs : List Word) (floor slots : Word) (b : Budget) (calls : Nat) (host : Host)
    (paid : Funded xs.length slots b) :
    let u := Delivery.extendUsage (Alarms.pipeline.usage [xs] [floor,slots] b calls)
      (result xs floor slots b calls host).extraSteps
    let held := xs.length + Alarms.used xs floor slots
    u.Fits b ∧ u.steps.peak ≤ 29*xs.length + 3876 ∧
      u.cells = .ofGate held held ∧ u.frames = .ofGate 1 1 := by
  have active := (admitted xs.length floor slots b).mpr paid
  have bound := Delivery.usage_pipeline ports.reserve Alarms.pipeline [xs] [floor,slots] b calls
    active (Delivery.extraSteps_le ports (decision xs floor slots b) calls host)
  have old := (Delivery.admitted_pipeline ..).mp active
  obtain ⟨_,cells,frames⟩ := Alarms.usage xs floor slots b calls ((Alarms.admitted ..).mp old.1)
  refine ⟨bound.2,?_,?_,?_⟩
  · have ceiling := bound.1.1.1
    simp only [sizes,List.map_cons,List.map_nil,price] at ceiling
    exact ceiling
  · simp only [Delivery.extendUsage,Usage.seq,Usage.tick,cells,Demand.seq_zero,Demand.valid_ofGate]
  · simp only [Delivery.extendUsage,Usage.seq,Usage.tick,frames,Demand.seq_zero,Demand.valid_ofGate]

private def retry (ys : List Word) (host : Host) : Nat → Receipt
  | 0 => ⟨some 2,none,[]⟩
  | _+1 =>
    match host "backup" ys with
    | .accept => ⟨some 4,some ys,[⟨"backup",.accept⟩]⟩
    | .refuse => ⟨some 3,some ys,[⟨"backup",.refuse⟩]⟩
    | .abort => ⟨none,some ys,[⟨"backup",.abort⟩]⟩

/-- Settlement of a valid, admitted packet. A refusal spends the first
credit even when no credit remains for the backup. An interrupted call
has no numeric status and never triggers another attempt. -/
def attempt (ys : List Word) (host : Host) : Nat → Receipt
  | 0 => ⟨some 2,none,[]⟩
  | n+1 =>
    match host "primary" ys with
    | .accept => ⟨some 4,some ys,[⟨"primary",.accept⟩]⟩
    | .refuse =>
      let next := retry ys host n
      ⟨next.status,some ys,⟨"primary",.refuse⟩ :: next.attempts⟩
    | .abort => ⟨none,some ys,[⟨"primary",.abort⟩]⟩

private theorem finish_offer (ys : List Word) (host : Host) (n : Nat) :
    Delivery.finish ports (.offer ys) n host = attempt ys host n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

private theorem two_attempts (ys : List Word) (host : Host) (n : Nat) :
    (Delivery.finish ports (.offer ys) n host).attempts =
      [⟨"primary", .refuse⟩,⟨"backup",host "backup" ys⟩] ↔
      2 ≤ n ∧ host "primary" ys = .refuse := by
  rw [finish_offer]
  match n with
  | 0 => simp [attempt]
  | 1 => cases h : host "primary" ys <;> simp [attempt,retry,h]
  | n+2 => cases h : host "primary" ys <;> cases t : host "backup" ys <;> simp [attempt,retry,h,t]

private theorem debit (ys : List Word) (host : Host) (n : Nat) (credit : 0 < n)
    (refused : host "primary" ys = .refuse) :
    let r := attempt ys host n
    (r.spent,r.remaining n,r.extraSteps,r.extraOps) =
      (min n 2, n - 2, min n 2, 4 * min n 2) := by
  match n with
  | 0 => cases credit
  | 1 => simp [attempt,refused,retry,Receipt.remaining,Receipt.extraOps,Receipt.extraSteps,Receipt.spent]
  | n+2 =>
    have enough : 2 ≤ n+2 := by omega
    cases t : host "backup" ys <;>
      simp [attempt,refused,retry,t,Receipt.remaining,Receipt.extraOps,Receipt.extraSteps,
        Receipt.spent,Nat.min_eq_right enough]

private theorem staged {c bs ps} (a : Pipeline.Certificate c bs ps)
    (xs : List Word) (mem : Memory.Words) (count : c.readers = 1) (ok : Memory.Contains mem 0 xs) :
    Memory.Staged a.image.gate mem [xs] := by
  intro i hi
  change i < c.readers at hi
  rw [count] at hi
  have zero : i = 0 := by omega
  subst i
  simpa [Pipeline.Prepared.image,Pipeline.Prepared.gate,Plan.base,Stream.readAt] using ok

section
variable (xs : List Word) (floor slots steps cells frames calls : Word)
    (mem : Memory.Words) (host : Host)
    (len : xs.length < 2^32)
    (loaded : Funded xs.length slots (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- The checked guest has the same receipt and meter under either an
unrestricted memory or the exact input and scratch access mask. Denied
requests need no initialized samples. The meter includes the terminal
check even if a host call aborts. -/
theorem execute :
    let r := result xs floor slots (allowance steps cells frames) calls.toNat host
    let base := plan.tally [xs] [floor,slots] steps cells frames calls
    let fee := {base with ops := base.ops + r.extraOps}
    let go := fun w => Delivery.invokePipeline ports plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [floor,slots] host w
    let request := ports.meter (certificate.boundAt [xs.length] [floor,slots])
    go [] = (some r,fee) ∧ go (access xs floor slots) = (some r,fee) ∧
      fee.Le request ∧ request.Le cap.toCost := by
  have replay := Delivery.pipeline_deployed certificate [xs] [floor,slots] steps cells frames calls
    (by simpa [span,sizes]) shape.1.symm shape.2.symm mem host
    (fun yes => staged certificate xs mem shape.1 (loaded ((admitted ..).mp yes)))
    [floor,slots] (Or.inr rfl)
  simp only [sizes,List.map_cons,List.map_nil,publication,watched xs floor slots len,bill] at replay
  exact replay

def invoke := (Delivery.invokePipeline ports plan bytes mem [BitVec.ofNat 32 xs.length]
  steps cells frames calls [floor,slots] host).1

theorem receipt :
    invoke xs floor slots steps cells frames calls mem host =
      some (result xs floor slots (allowance steps cells frames) calls.toNat host) :=
  congrArg Prod.fst (execute xs floor slots steps cells frames calls mem host len loaded).1

/-- The offered words denote the exact positions, or the overflow tag and
exact count, for either destination. This includes refusals and host aborts. -/
theorem offered (ys : List Nat) :
    (invoke xs floor slots steps cells frames calls mem host).bind
      (fun r => r.sent.map (List.map BitVec.toNat)) = some ys ↔
      Funded xs.length slots (allowance steps cells frames) ∧ 2 ≤ limit slots ∧
      0 < calls.toNat ∧ ys =
        if hits xs floor + 1 ≤ limit slots then
          0 :: xs.zipIdx.filterMap (fun (x,i) => if floor ≤ x then some i else none)
        else [1,hits xs floor] := by
  rw [receipt xs floor slots steps cells frames calls mem host len loaded]
  simp only [Option.bind_some,result,Delivery.sent_eq,decision]
  by_cases paid : Funded xs.length slots (allowance steps cells frames)
  · rw [ite_eq_left paid, and_iff_right paid]
    by_cases valid : 2 ≤ limit slots
    · rw [ite_eq_left valid, and_iff_right valid]
      by_cases credit : 0 < calls.toNat <;>
        simp [credit,Alarms.packet_nat xs floor slots len,eq_comm]
    · simp [valid]
  · simp [paid]

theorem settlement (paid : Funded xs.length slots (allowance steps cells frames))
    (valid : 2 ≤ limit slots) :
    invoke xs floor slots steps cells frames calls mem host =
      some (attempt (packet xs floor slots) host calls.toNat) := by
  rw [receipt xs floor slots steps cells frames calls mem host len loaded,
      result,decision,ite_eq_left paid,ite_eq_left valid,finish_offer]

/-- The backup sees the exact same packet precisely on a funded, valid
request with at least two credits whose primary explicitly refused. -/
theorem backup_iff :
    let ys := packet xs floor slots
    (invoke xs floor slots steps cells frames calls mem host).map Receipt.attempts =
      some [⟨"primary",.refuse⟩,⟨"backup",host "backup" ys⟩] ↔
      Funded xs.length slots (allowance steps cells frames) ∧ 2 ≤ limit slots ∧
        2 ≤ calls.toNat ∧ host "primary" ys = .refuse := by
  intro ys
  rw [receipt xs floor slots steps cells frames calls mem host len loaded]
  simp only [result,decision,Option.map_some,Option.some.injEq]
  by_cases paid : Funded xs.length slots (allowance steps cells frames)
  · rw [ite_eq_left paid, and_iff_right paid]
    by_cases valid : 2 ≤ limit slots
    · rw [ite_eq_left valid, and_iff_right valid]
      exact two_attempts ys host calls.toNat
    · simp [valid,Delivery.finish]
  · simp [paid,Delivery.finish]

/-- After a primary refusal, a failed split costs one further step. With
credit for the backup, the split and second attempt cost both reserved
steps. Each extra step corresponds to four guest instructions. -/
theorem after_refusal (paid : Funded xs.length slots (allowance steps cells frames))
    (valid : 2 ≤ limit slots) (credit : 0 < calls.toNat)
    (refused : host "primary" (packet xs floor slots) = .refuse) :
    let n := calls.toNat
    (invoke xs floor slots steps cells frames calls mem host).map
      (fun r => (r.spent,r.remaining n,r.extraSteps,r.extraOps)) =
      some (min n 2, n - 2, min n 2, 4 * min n 2) := by
  rw [settlement xs floor slots steps cells frames calls mem host len loaded paid valid]
  exact congrArg some (debit _ _ _ credit refused)

end

end Lorenz.Library.AlarmFallback
