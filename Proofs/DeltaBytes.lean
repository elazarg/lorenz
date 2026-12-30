import Proofs.Delta
import Lorenz.Plugin.Chain.Replay

/-!
# Publishing an encoded and decoded request

Both stages are adapters of the public loans in `lib/codec.lorlib`.
The host supplies the same preceding sample twice. The intermediate
words stay in scratch, and the only possible offer is the original input.
-/
namespace Lorenz.Proofs.Delta
open Plugin Scalar Lorenz.Stream

def client := include_str "../examples/plugins/delta-roundtrip.lor"

def inputs : Named.Source :=
  ⟨"delta-roundtrip.lor", [
    ("../../lib/codec.lorlib",source),
    ("delta-roundtrip.lor",client)]⟩

def cap : Wasm.Bill := ⟨⟨327742,6,2⟩,18,1,426⟩

def bytes : ByteArray := ⟨⟨[
  0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00,0x01,0x27,0x04,0x60,0x02,0x7f,0x7f,0x01,
  0x7f,0x60,0x07,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x01,0x7f,0x60,0x06,0x7f,0x7f,
  0x7f,0x7f,0x7f,0x7f,0x02,0x7f,0x7f,0x60,0x06,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x01,
  0x7f,0x02,0x12,0x01,0x06,0x6c,0x6f,0x72,0x65,0x6e,0x7a,0x07,0x70,0x75,0x62,0x6c,
  0x69,0x73,0x68,0x00,0x00,0x03,0x04,0x03,0x01,0x02,0x03,0x05,0x04,0x01,0x01,0x01,
  0x01,0x06,0x08,0x01,0x7f,0x00,0x41,0xa8,0xd5,0x02,0x0b,0x07,0x1a,0x03,0x03,0x72,
  0x75,0x6e,0x00,0x01,0x06,0x6d,0x65,0x6d,0x6f,0x72,0x79,0x02,0x00,0x07,0x73,0x63,
  0x72,0x61,0x74,0x63,0x68,0x03,0x00,0x0a,0xb0,0x02,0x03,0x6c,0x01,0x01,0x7f,0x20,
  0x00,0x41,0xd5,0x2a,0x4b,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x01,0x41,0x0b,0x20,
  0x00,0x6c,0x41,0x03,0x6a,0x41,0x09,0x20,0x00,0x6c,0x41,0x03,0x6a,0x6a,0x41,0x06,
  0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x02,0x20,0x00,0x20,0x00,0x6a,0x20,
  0x00,0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x03,0x45,0x04,0x40,0x41,0x00,
  0x0f,0x0b,0x20,0x00,0x20,0x01,0x20,0x02,0x20,0x03,0x20,0x04,0x20,0x05,0x10,0x02,
  0x21,0x07,0x45,0x04,0x40,0x41,0x01,0x0f,0x0b,0x20,0x07,0x20,0x01,0x20,0x02,0x20,
  0x03,0x20,0x04,0x20,0x06,0x10,0x03,0x0b,0x51,0x01,0x04,0x7f,0x41,0x00,0x21,0x09,
  0x02,0x40,0x03,0x40,0x20,0x09,0x20,0x00,0x4f,0x0d,0x01,0x20,0x09,0x41,0x02,0x74,
  0x28,0x02,0x00,0x21,0x07,0x20,0x07,0x20,0x05,0x6b,0x21,0x07,0x20,0x05,0x20,0x07,
  0x6a,0x21,0x05,0x20,0x08,0x41,0x02,0x74,0x20,0x07,0x36,0x02,0xd4,0xaa,0x01,0x20,
  0x08,0x41,0x01,0x6a,0x21,0x08,0x20,0x09,0x41,0x01,0x6a,0x21,0x09,0x0c,0x00,0x0b,
  0x0b,0x41,0x01,0x21,0x06,0x20,0x06,0x20,0x08,0x0b,0x6f,0x01,0x04,0x7f,0x41,0x00,
  0x21,0x09,0x02,0x40,0x03,0x40,0x20,0x09,0x20,0x00,0x4f,0x0d,0x01,0x20,0x09,0x41,
  0x02,0x74,0x28,0x02,0xd4,0xaa,0x01,0x21,0x07,0x20,0x05,0x20,0x07,0x6a,0x21,0x07,
  0x20,0x07,0x21,0x05,0x20,0x08,0x41,0x02,0x74,0x20,0x07,0x36,0x02,0xa8,0xd5,0x02,
  0x20,0x08,0x41,0x01,0x6a,0x21,0x08,0x20,0x09,0x41,0x01,0x6a,0x21,0x09,0x0c,0x00,
  0x0b,0x0b,0x41,0x01,0x21,0x06,0x20,0x06,0x45,0x04,0x40,0x41,0x01,0x0f,0x0b,0x20,
  0x04,0x45,0x04,0x40,0x41,0x02,0x0f,0x0b,0x41,0xa8,0xd5,0x02,0x20,0x08,0x10,0x00,
  0x04,0x40,0x41,0x04,0x0f,0x0b,0x41,0x03,0x0f,0x0b]⟩⟩

def deployed : Chain.Replay inputs bytes cap :=
  Chain.replay _ _ _ prepareOptimized prepareOptimized (by decide +kernel) (by decide +kernel)

abbrev chain : Chain := deployed.client.parsed

def encoder : Loan.Pass encode := (Loan.Pass.check encode).toOption.get (by decide +kernel)
def decoder : Loan.Pass decode := (Loan.Pass.check decode).toOption.get (by decide +kernel)

theorem signature :
    chain.limit = 5461 ∧ chain.cut = 1 ∧ chain.splitAt = 1 ∧
    chain.readers = 1 ∧ chain.params = 2 ∧
    chain.first.provider = encoder.provider.accept (.lit 1) ∧
    chain.last.provider = decoder.provider.accept (.lit 1) := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem layout :
    deployed.plan.gate.readers = 1 ∧ deployed.plan.gate.base 0 = 0 ∧
    deployed.plan.first.scratch = 5461 ∧ deployed.plan.last.base 0 = 5461 ∧
    deployed.plan.last.scratch = 10922 := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

private theorem pass_cost {f : Loan.Func} (p : Loan.Pass f) (n : Nat) :
    p.provider.costAt [n] = f.cost n + 2*n := by
  change p.provider.cost (max n 0) = _
  rw [Nat.max_zero, p.cost]

private theorem pass_width {f : Loan.Func} (p : Loan.Pass f) (n : Nat) :
    p.provider.widthAt [n] = n := by
  change p.provider.width (max n 0) = _
  rw [Nat.max_zero, p.width]

/-- Each pass pays for one extra emit per word and its acceptance test.
The input, intermediate and final output can all be live at once. -/
theorem price (n : Nat) : chain.quote [n] = ⟨20*n + 12, 3*n, 1⟩ := by
  obtain ⟨_,cut,_,_,_,first,last⟩ := signature
  simp [Chain.quote,cut,first,last,pass_cost,pass_width,encode_cost,decode_cost,Expr.cost]
  constructor <;> omega

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 5461 ∧ 20*n + 12 ≤ b.steps ∧ 3*n ≤ b.cells ∧ 1 ≤ b.frames

theorem admitted (n : Nat) (b : Budget) :
    chain.admitted [n] b = true ↔ Funded n b := by
  rw [Chain.admitted_iff,signature.1,price]
  simp [Funded,span]

private theorem accepted {f : Loan.Func} (p : Loan.Pass f) (xs : List Word) (seed : Word) :
    (p.provider.accept (.lit 1)).run [xs] [seed] = ((f.run xs [] [seed]).1,1) := by
  rw [Func.run_accept _ _ _ _ rfl, p.run]
  rfl

theorem stages (xs : List Word) (p : Word) :
    chain.first.provider.run [xs] [p] = ((encode.run xs [] [p]).1,1) ∧
    chain.last.provider.run [(encode.run xs [] [p]).1] [p] = (xs,1) := by
  obtain ⟨_,_,_,_,_,first,last⟩ := signature
  rw [first,last,accepted,accepted,roundtrip]
  exact ⟨rfl,rfl⟩

/-- The live-cell peak attains the quoted bound on every admitted
input, including when there is no credit for a host call. -/
theorem cells (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (paid : Funded xs.length b) :
    (chain.usage [xs] [p,p] b calls).cells = .ofGate (3 * xs.length) (3 * xs.length) := by
  obtain ⟨_,cut,splitAt,_,_,first,last⟩ := signature
  have ok : chain.admitted (sizes [xs]) b = true := (admitted _ _).mpr paid
  have run := (stages xs p).1
  unfold Func.run at run
  obtain ⟨data,valid⟩ := Prod.mk.inj run
  rw [chain.cells_eq _ _ _ _ ok]
  simp only [cut,splitAt,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    valid,data]
  simp [first,last,Func.peak_accept,Loan.Pass.peak,Loan.Func.length,sizes,Nat.succ_mul]

def result (xs : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) : Outcome :=
  if Funded xs.length b then
    if 0 < calls then ⟨if host xs then 4 else 3,some xs⟩ else ⟨2,none⟩
  else ⟨0,none⟩

theorem outcome (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    chain.run [xs] [p,p] b calls host = result xs b calls host := by
  obtain ⟨_,cut,splitAt,_⟩ := signature
  obtain ⟨first,last⟩ := stages xs p
  simp [Chain.run,cut,splitAt,sizes,admitted,first,last,settle_eq,result]

/-- A refusal spends the same single credit as an acknowledgement,
even when the input is empty. -/
theorem debit (xs : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    let out := result xs b calls host
    out.spent = (if Funded xs.length b ∧ 0 < calls then 1 else 0) ∧
      out.remaining calls + out.spent = calls := by
  constructor
  · by_cases paid : Funded xs.length b
    · simp only [result, ite_eq_left paid, and_iff_right paid]
      split <;> rfl
    · rw [result, ite_eq_right paid, ite_eq_right (mt And.left paid)]
      rfl
  · rw [← outcome xs 0]
    exact (chain.conservation [xs] [0,0] b calls host).2

theorem sent_iff (xs ys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (result xs b calls host).sent = some ys ↔ Funded xs.length b ∧ 0 < calls ∧ ys = xs := by
  rw [result]
  split
  · rename_i paid
    split
    · rename_i credit
      simp only [and_iff_right paid, and_iff_right credit, Option.some.injEq]
      exact eq_comm
    · rename_i none
      simp [none]
  · rename_i denied
    simp only [denied, false_and, reduceCtorEq]

/-- Each pass may read exactly its own initialized input and write up
to the same length of scratch. No extra capacity is exposed. -/
def mask (n : Nat) : Chain.Watch :=
  ⟨Memory.regions deployed.plan.first [n] n, Memory.regions deployed.plan.last [n] n⟩

/-- Neither stage may store in any part of the reserved input region.
The checkpoint mask excludes writes there as well. -/
theorem protects_input (n i : Nat) (inside : i < 5461) :
    (mask n).first.store i = false ∧ (mask n).last.store i = false ∧
    ∀ mark count, (mask n).first.pending mark count i = false ∧
      (mask n).last.pending mark count i = false := by
  obtain ⟨_,_,left,_,right⟩ := layout
  have large : i < 10922 := by omega
  simp [mask,Memory.regions,left,right,Nat.not_le_of_lt inside,Nat.not_le_of_lt large]
  intros
  constructor <;> omega

theorem watched (xs : List Word) (p : Word) :
    chain.watch deployed.plan [xs] [p,p] = mask xs.length := by
  obtain ⟨_,cut,splitAt,_,_,first,last⟩ := signature
  simp [Chain.watch,cut,splitAt,first,last,Func.output_accept,Loan.Pass.run,Func.peak_accept,Loan.Pass.peak,
    sizes,Loan.Func.length,mask]

section
variable (xs : List Word) (p steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (loaded : Funded xs.length (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- The checked bytes produce the same outcome and path cost under
unrestricted and masked execution. Denial needs no staged input. -/
theorem execute :
    let args := [p,p]
    let fee := deployed.plan.tally [xs] args steps cells frames calls
    let expected := (some (result xs (allowance steps cells frames) calls.toNat host),fee)
    let go := fun w => Chain.invokeMeter deployed.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls args host w
    let limit := deployed.certificate.boundAt [xs.length]
    go {} = expected ∧ go (mask xs.length) = expected ∧ fee.Le limit ∧ limit.Le cap.toCost := by
  obtain ⟨_,_,_,count,arity,_⟩ := signature
  have gate := admitted xs.length (allowance steps cells frames)
  have ran := outcome xs p (allowance steps cells frames) calls.toNat host
  have watch := watched xs p
  unfold chain at count arity gate ran watch
  have h := deployed.metered [xs] [p,p] steps cells frames calls mem host
    (by simpa [span,sizes]) count.symm arity.symm (by
      intro yes i hi
      rw [layout.1] at hi
      have zero : i = 0 := by omega
      rw [zero,layout.2.1]
      exact loaded (gate.mp yes))
  rw [ran,watch] at h
  exact h

/-- The single host-visible payload is the unmodified input, including
when the host refuses it. This also covers successful empty offers. -/
theorem publishes (ys : List Word) :
    let allowed := Funded xs.length (allowance steps cells frames) ∧ 0 < calls.toNat ∧ ys = xs
    let sent := fun w => (deployed.invoke mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [p,p] host w).bind Outcome.sent
    (sent {} = some ys ↔ allowed) ∧ (sent (mask xs.length) = some ys ↔ allowed) := by
  obtain ⟨plain,guarded,_⟩ := execute xs p steps cells frames calls mem host len loaded
  simp only [Chain.Replay.invoke,plain,guarded,Option.bind_some,sent_iff,and_self]

/-- Invocation receipts conserve the host grant. Only a funded
publication attempt with a positive call grant consumes a credit. -/
theorem receipt :
    let b := allowance steps cells frames
    let good := fun r : Outcome =>
      r.spent = (if Funded xs.length b ∧ 0 < calls.toNat then 1 else 0) ∧
      r.remaining calls.toNat + r.spent = calls.toNat
    let go := fun w => deployed.invoke mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [p,p] host w
    ∃ r, go {} = some r ∧ go (mask xs.length) = some r ∧ good r := by
  obtain ⟨plain,guarded,_⟩ := execute xs p steps cells frames calls mem host len loaded
  exact ⟨_,congrArg Prod.fst plain,congrArg Prod.fst guarded,debit xs _ _ host⟩

end
end Lorenz.Proofs.Delta
