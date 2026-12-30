import Proofs.BookingBytes
import Lorenz.Plugin.GatePrice

/-!
# Warehouse admission, one Wasm instruction at a time

The two byte strings have different bodies. In each module the decoder
selects the sole defined function via the `run2` export and reads its
first 58 top-level instructions, including every nested arm. The proof
below covers all seven i32 arguments without assumptions on the data,
the grants or the host.
-/
namespace Lorenz.Library.Booking
open Plugin Wasm GateCode

/-- Exact counts and peaks, ordered by the first failed test. The last
row is the cost to reach the body of an admitted request. -/
def charges : Schedule :=
  ⟨⟨22,3,1⟩, ⟨46,5,1⟩, ⟨58,5,1⟩, ⟨61,5,1⟩, ⟨59,5,1⟩⟩

variable {src : Named.Source} {bytes : ByteArray} {cap : Bill}

structure Interface (r : Replay src bytes cap) : Prop where
  name : r.plan.exportName = "run2"
  count : (code r.plan).length = 58
  top : r.plan.top = 21
  work : r.plan.steps.cost.control = 0
  space : r.plan.cells.cost.control = 0
  fixed : schedule r.plan = charges
  pair : r.entry.provider.readers.length = 2
  scalar : r.entry.provider.params.length = 1
  limit : r.entry.limit = 9600
  caps : r.entry.caps = [9600,128]
  rates : r.entry.provider.stepRates = some [([.pair 1 1,.rows 0 3],9),([.rows 0 3],88),
      ([.pair 1 1],32),([],64)]
  area : r.entry.provider.widthRates = some [([.rows 0 3],2)]

theorem first_gate : Interface first := by
  constructor
  kernel_rfls

theorem second_gate : Interface second := by
  constructor
  kernel_rfls

/-- All lengths, including those outside the memory layout, reach a
total decision. The only extra local written by the gate is local 21,
which records the longer input for use by the rest of the function. -/
def expected (e : Entry) (bins holds level steps cells frames calls : Word) : Prefix.Trace :=
  let ns := [bins.toNat,holds.toNat]
  let b := allowance steps cells frames
  let vs := [bins,steps,cells,frames,calls,holds,level]
  let w := store (Scalar.values vs) 21 (BitVec.ofNat 32 (max bins.toNat holds.toNat))
  some (if e.admitted ns b then .next w [] else .returned 0, charges.forRequest e ns b)

private theorem atEntry (r : Replay src bytes cap) (h : Interface r)
    (bins holds level steps cells frames calls : Word) :
    Prefix.invoke bytes "run2" 58 [bins,steps,cells,frames,calls,holds,level] =
      expected r.entry bins holds level steps cells frames calls := by
  let ns := [bins.toNat,holds.toNat]
  have len : span ns < 2^32 := by simp [ns, span, Nat.max_lt, bins.isLt, holds.isLt]
  have count : ns.length = r.entry.provider.readers.length := h.pair.symm
  have arity : [level].length = r.entry.provider.params.length := h.scalar.symm
  have regs : r.plan.readers = 2 := r.certificate.readers.trans h.pair
  have args : arguments ns [level] steps cells frames calls =
      [bins,steps,cells,frames,calls,holds,level] := by simp [arguments,ns]
  have run := GateCode.admission r.certificate ns [level] steps cells frames calls
    len count arity
  have fee := paid r.certificate.toPrepared ⟨h.work,h.space⟩ ns [level] steps cells frames calls
    len count
  have lens := r.plan.lengths_arguments ns [level] steps cells frames calls len
    (count.trans r.certificate.readers.symm)
  dsimp only [Packing.exportName] at run fee
  rw [fee,h.fixed,h.name,h.count,Plan.gateEnv,lens,regs,h.top,args] at run
  simpa only [expected,ns,span,List.foldr_cons,List.foldr_nil,Nat.max_zero,
    Nat.not_succ_le_self,ite_false] using run

theorem admission (bins holds level steps cells frames calls : Word) :
    let vs := [bins,steps,cells,frames,calls,holds,level]
    Prefix.invoke fusedBytes "run2" 58 vs =
      expected fused bins holds level steps cells frames calls ∧
    Prefix.invoke separateBytes "run2" 58 vs =
      expected separate bins holds level steps cells frames calls := by
  constructor
  · exact atEntry first first_gate _ _ _ _ _ _ _
  · exact atEntry second second_gate _ _ _ _ _ _ _

def threshold (bins holds : Nat) : Budget :=
  let rows := bins / 3
  ⟨9 * rows * holds + 88 * rows + 32 * holds + 68, bins + holds + 2 * rows,1⟩

private theorem tariff (r : Replay src bytes cap) (h : Interface r) (bins holds : Nat) :
    r.entry.quote [bins,holds] = threshold bins holds := by
  simp [Entry.quote,Stream.Func.costAt,Stream.Func.widthAt,h.rates,h.area,
    Stream.amount,Stream.Rates.atLengths,Stream.Rates.eval,Stream.Rates.weight,
    Polynomial.eval,Stream.Factor.eval,threshold,Nat.mul_assoc,Nat.mul_comm,
    Nat.add_assoc]

private theorem sized (n h : Nat) : Within [n,h] 9600 [9600,128] ↔ n ≤ 9600 ∧ h ≤ 128 := by
  change (span [n,h] ≤ 9600 ∧
    (decide (n ≤ 9600) && (decide (h ≤ 128) && true)) = true) ↔ _
  simp [span]
  omega

def gateResult (bins holds level steps cells frames calls : Word) : Prefix.Trace :=
  let q := threshold bins.toNat holds.toNat
  if ¬ (bins.toNat ≤ 9600 ∧ holds.toNat ≤ 128) then some (.returned 0,charges.lengths)
  else if steps.toNat < q.steps then some (.returned 0,charges.steps)
  else if cells.toNat < q.cells then some (.returned 0,charges.cells)
  else if frames.toNat = 0 then some (.returned 0,charges.frames)
  else
    let vs := [bins,steps,cells,frames,calls,holds,level]
    let w := store (Scalar.values vs) 21 (BitVec.ofNat 32 (max bins.toNat holds.toNat))
    some (.next w [],charges.admitted)

private theorem report (r : Replay src bytes cap) (h : Interface r)
    (bins holds level steps cells frames calls : Word) :
    expected r.entry bins holds level steps cells frames calls =
      gateResult bins holds level steps cells frames calls := by
  simp only [expected, gateResult, Schedule.forRequest, allowance, Entry.admitted,
    h.limit, h.caps, tariff r h, sized, threshold]
  split <;> simp [*]
  repeat' first | rfl | omega | split
  all_goals simp [*]

/-- The same decision, costs and continuation state for both binaries.
The threshold uses unbounded natural arithmetic on unsigned ABI values.
In particular it does not wrap at the i32 boundary. -/
theorem identical (bins holds level steps cells frames calls : Word) :
    let vs := [bins,steps,cells,frames,calls,holds,level]
    let result := gateResult bins holds level steps cells frames calls
    Prefix.invoke fusedBytes "run2" 58 vs = result ∧
    Prefix.invoke separateBytes "run2" 58 vs = result := by
  obtain ⟨a,b⟩ := admission bins holds level steps cells frames calls
  exact ⟨a.trans (report first first_gate _ _ _ _ _ _ _),
    b.trans (report second second_gate _ _ _ _ _ _ _)⟩

end Lorenz.Library.Booking
