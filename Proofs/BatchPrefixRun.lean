import Proofs.VarintBytes
import Proofs.AllowancePolicy

/-!
# Private transfers before the audit call

The host supplies a byte list, a synchronous lookup snapshot and the
effective word grants after taking the minimum of the quote and any
caller caps. Staging overwrites just the live prefix of each separate
memory. Compilation, host copies and policy work lie outside the guests.
-/
namespace Lorenz.Library.BatchPrefix
open Plugin Scalar
open Payout.Natural (grouped)

structure Grant where
  steps : Word
  cells : Word
  frames : Word

def Grant.budget (g : Grant) := allowance g.steps g.cells g.frames

structure Request where
  wire : List UInt8
  control : Word
  calls : Word
  decode : Grant
  policy : Grant
  lookup : Lookup.Host

def Request.words (r : Request) := r.wire.map fun x => BitVec.ofNat 32 x.toNat

@[simp] theorem Request.length (r : Request) : r.words.length = r.wire.length :=
  by simp [words]

structure Stale where
  bytes : Packed.Bytes
  words : Memory.Words

def stageWords (xs : List Word) (mem : Memory.Words) : Memory.Words :=
  fun i => xs[i]?.getD (mem i)

theorem staged (xs : List Word) (mem : Memory.Words) :
    Memory.Contains (stageWords xs mem) 0 xs := by
  intro i x h
  simp [stageWords,h]

def stageBytes (xs : List UInt8) (mem : Packed.Bytes) : Packed.Bytes :=
  fun i => xs[i]?.getD (mem i)

theorem bytes_staged (r : Request) (mem : Packed.Bytes) :
    Memory.Contains (Packed.expand (stageBytes r.wire mem)) 0 r.words := by
  intro i x h
  rw [Request.words,List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨b,hit,rfl⟩ := h
  simp [Packed.expand,stageBytes,hit]

/-- The second pass starts only after the first internal callback, which
has already spent one credit. Subtract before converting back to i32. -/
def Request.next (r : Request) := BitVec.ofNat 32 (r.calls.toNat - 1)

@[simp] theorem Request.next_value (r : Request) : r.next.toNat = r.calls.toNat - 1 := by
  rw [next,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := r.calls.isLt; omega)]

def receive (o : Outcome) := if o.status = 4 then o.sent else none

def release (a : Lookup.Receipt) :=
  if a.publication.status = some 4 then a.publication.sent else none

/-- A skipped stage has no receipt. An aborted lookup still has one,
with the failed request included in its log. -/
structure Receipt where
  raw : Option Outcome
  report : Option Lookup.Receipt

def Receipt.decoded (p : Receipt) := p.raw.bind receive
def Receipt.sent (p : Receipt) := p.report.bind release
def Receipt.queries (p : Receipt) := (p.report.map Lookup.Receipt.queries).getD []
def Receipt.spent (p : Receipt) :=
  (p.raw.map Outcome.spent).getD 0 + (p.report.map Lookup.Receipt.spent).getD 0
def Receipt.remaining (p : Receipt) (calls : Nat) := calls - p.spent

/-- Both private callbacks acknowledge their packets. The explicit length
guards preserve the difference between skipping a stage and its denial.
They also protect both length conversions against wraparound. -/
def unpack (r : Request) (mem : Stale) : Option Outcome :=
  if r.wire.length ≤ 13104 then
    Mixed.invoke Varint.decoder.plan Varint.decoderBytes (stageBytes r.wire mem.bytes)
      [BitVec.ofNat 32 r.wire.length] r.decode.steps r.decode.cells r.decode.frames
      r.calls [] (fun _ => true)
  else none

def query (r : Request) (mem : Stale) (xs : List Word) : Option Lookup.Receipt :=
  if xs.length ≤ 512 then
    Allowance.invoke xs r.control r.policy.steps r.policy.cells r.policy.frames
      r.next (stageWords xs mem.words) r.lookup (fun _ _ => .accept)
  else none

def runWith (r : Request) (mem : Stale) (policy : List Word → Option Lookup.Receipt) : Receipt :=
  let first := unpack r mem
  ⟨first,(first.bind receive).bind policy⟩

def run (r : Request) (mem : Stale) := runWith r mem (query r mem)

/-- All conditions for a report, expressed without any intermediate
machine state. Each distinct payee costs one lookup in addition to the
two internal publication calls. -/
def Ready (r : Request) (xs report : List Word) : Prop :=
  Varint.Funded r.wire.length r.decode.budget ∧ r.words = Varint.encode xs ∧
  Allowance.Funded xs.length r.policy.budget ∧ Allowance.Valid xs r.control ∧
  (grouped xs).length + 2 ≤ r.calls.toNat ∧ Allowance.Balances r.lookup (grouped xs) report

end Lorenz.Library.BatchPrefix
