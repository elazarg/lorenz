import Proofs.GatherBytes
import Lorenz.Plugin.MemoryMeter
import Lorenz.Stream.Append
import Lorenz.Stream.Fold

/-!
# Ordered gather with all-or-nothing publication

The scan writes each successful lookup in request order, even after a
miss. The host sees a publication only if every unsigned index was valid.
-/
namespace Lorenz.Library.Gather
open Plugin Lorenz.Stream Lorenz.Stream.Fold Scalar

def values (table keys : List Word) : List Word :=
  keys.filterMap fun i => table[i.toNat]?

def valid (table keys : List Word) : Bool :=
  keys.all fun i => table[i.toNat]?.isSome

theorem valid_iff (table keys : List Word) :
    valid table keys = true ↔ ∀ i ∈ keys, i.toNat < table.length := by
  simp [valid, List.all_eq_true]

private def step (table : List Word) (s : Registers) (i : Word) : Registers :=
  match table[i.toNat]? with
  | some v => (s.1, v :: s.2)
  | none => (1, s.2)

private theorem visit_step (table keys : List Word) :
    Fold.Implements [table,keys] "i" visit (register "bad") (step table) := by
  intro f i k
  cases hit : table[i.toNat]? <;>
    simp [visit, Block.code, Block.exits, guardRunning, Prog.run, Prog.thenRun,
      sem, Test.choose, readAt, Act.apply, Expr.eval, Expr.run, observe, register,
      Frame.env_write, env_mk, output_push, output_write, cursors_write, step, hit]

private theorem collect (table keys : List Word) (s : Registers) :
    keys.foldl (step table) s =
      (if valid table keys then s.1 else 1, (values table keys).reverse ++ s.2) := by
  induction keys generalizing s with
  | nil => simp [valid, values]
  | cons i keys ih =>
    rw [List.foldl_cons, ih]
    cases hit : table[i.toNat]? <;> simp [step, values, valid, hit]

private def finish (s : Registers) := (s.2.reverse, flag (s.1 == 0))

theorem run (table keys : List Word) :
    deployed.entry.provider.run [table,keys] [] = (values table keys, flag (valid table keys)) := by
  have scan : deployed.entry.provider.run [table,keys] [] =
      finish (keys.foldl (step table) (0,[])) := by
    unfold Func.run Func.pass
    rw [checked]
    let start := (deployed.entry.provider.start [table,keys] []).write "bad" 0
    exact congrArg finish (scanned (visit_step table keys) rfl 1 start 0)
  rw [scan, collect]
  cases valid table keys <;> simp [finish]

theorem peak (table keys : List Word) :
    (deployed.entry.provider.pass [table,keys] []).1.sink.high = (values table keys).length := by
  rw [Func.peak_eq _ _ _ (by rw [checked]; rfl), run]

/-- Position by position, including repeated requests. -/
theorem lookup (table keys : List Word) (ok : valid table keys = true) (j : Nat) :
    (values table keys)[j]? = keys[j]?.bind fun i => table[i.toNat]? := by
  induction keys generalizing j with
  | nil => simp [values]
  | cons i keys ih =>
    cases hit : table[i.toNat]? <;> simp [valid, hit] at ok
    cases j <;> simp [values, hit]
    exact ih ((valid_iff ..).mpr ok) _

abbrev Funded (t n : Nat) (b : Budget) : Prop :=
  t ≤ 4096 ∧ n ≤ 4096 ∧ 6*n+11 ≤ b.steps ∧ t+n+n ≤ b.cells ∧ 1 ≤ b.frames

def result (table keys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    Outcome :=
  if Funded table.length keys.length b then
    if valid table keys then
      if 0 < calls then ⟨if host (values table keys) then 4 else 3, some (values table keys)⟩
      else ⟨2, none⟩
    else ⟨1, none⟩
  else ⟨0, none⟩

theorem miss (table keys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool)
    (bad : ∃ i ∈ keys, table.length ≤ i.toNat) :
    result table keys b calls host =
      if Funded table.length keys.length b then ⟨1,none⟩ else ⟨0,none⟩ := by
  obtain ⟨i, hi, out⟩ := bad
  have h : ¬ valid table keys = true := fun ok =>
    Nat.not_lt.mpr out ((valid_iff table keys).mp ok i hi)
  simp [result, h]

theorem empty (table : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    result table [] b calls host =
      if Funded table.length 0 b then
        if 0 < calls then ⟨if host [] then 4 else 3, some []⟩ else ⟨2,none⟩
      else ⟨0,none⟩ := by
  simp [result, valid, values]
  rfl

/-- Separate the source facts about a gather implementation from the
memory and metering proof for any replay with this behavior. -/
structure Verified {src code bound} (r : Replay src code bound) : Prop where
  readers : r.entry.provider.readers.length = 2
  params : r.entry.provider.params = []
  size : r.entry.limit = 4096
  quote : ∀ t n, r.entry.quote [t,n] = ⟨6*n+11,t+n+n,1⟩
  pass : ∀ table keys, r.entry.provider.run [table,keys] [] =
    (values table keys, flag (valid table keys))
  high : ∀ table keys, (r.entry.provider.pass [table,keys] []).1.sink.high =
    (values table keys).length

/-- `verified.gather` and `verified.scratch` specialize the two deployment
theorems below to the submitted bytes and the included gather source. -/
theorem verified : Verified deployed := ⟨count, arity, limit, price, run, peak⟩

namespace Verified
variable {src bytes cap} {r : Replay src bytes cap} (d : Verified r)
include d

theorem admitted (t n : Nat) (b : Budget) :
    r.entry.admitted [t,n] b = true ↔ Funded t n b := by
  rw [Entry.admitted, d.size, d.quote]
  simp [Funded, span, Nat.max_le, and_assoc]

theorem outcome (table keys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    r.entry.run [table,keys] [] b calls host = result table keys b calls host := by
  simp only [Entry.run, sizes, List.map_cons, List.map_nil, d.admitted, d.pass, settle_eq, result]
  cases valid table keys <;> simp [flag]

/-- Admission reserves one output word per request. The pass borrows
and releases only as many scratch words as there are hits. -/
theorem cells (table keys : List Word) (b : Budget) (calls : Nat)
    (funded : Funded table.length keys.length b) :
    let total := table.length + keys.length + (values table keys).length
    (r.entry.usage [table,keys] [] b calls).cells = .ofGate total total := by
  have gate := (d.admitted _ _ _).mpr funded
  simpa [sizes, d.high] using r.entry.cells_eq [table,keys] [] b calls gate

private theorem staged (table keys : List Word) (mem : Memory.Words)
    (ht : Memory.Contains mem 0 table) (hk : Memory.Contains mem 4096 keys) :
    Memory.Staged r.plan mem [table,keys] := by
  intro i hi
  have len : r.plan.limit = 4096 := r.certificate.limit.trans d.size
  rw [show r.plan.readers = 2 from r.certificate.readers.trans d.readers] at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simpa [Plan.base, readAt] using ht
  · simpa [Plan.base, readAt, len] using hk

/-- The checked module, with arbitrary host replies and i32 grants.
Restricting loads to the two initialized prefixes and stores to the
actual number of hits preserves both the outcome and the meter. -/
theorem gather (table keys : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (t : table.length < 2^32) (n : keys.length < 2^32)
    (loaded : Funded table.length keys.length (allowance steps cells frames) →
      Memory.Contains mem 0 table ∧ Memory.Contains mem 4096 keys) :
    let bill := r.bill [table,keys] [] steps cells frames calls
    let expected :=
      (some (result table keys (allowance steps cells frames) calls.toNat host), bill.toCost)
    let go := fun a => Memory.invokeMeter r.plan bytes mem
      [BitVec.ofNat 32 table.length, BitVec.ofNat 32 keys.length] steps cells frames calls [] host a
    go {} = expected ∧
      go (Memory.regions r.plan [table.length,keys.length] (values table keys).length) = expected ∧
      bill.Fits cap := by
  obtain ⟨plain, watched, _⟩ := r.certificate.deployed_meter
    [table,keys] [] steps cells frames calls mem host
    (by simp [sizes, span]; omega) (by simp [d.readers]) (by simp [d.params]) (by
      intro ok
      obtain ⟨ht,hk⟩ := loaded ((d.admitted table.length keys.length _).mp ok)
      exact d.staged table keys mem ht hk)
  rw [d.outcome] at plain
  rw [d.outcome, d.high] at watched
  exact ⟨plain, watched, r.bounded ..⟩

/-- After admission, every hit remains in linear memory. This includes
hits after a miss, even though validation prevents publication.
Offsets count words. Outside those writes all old contents survive. -/
theorem scratch (table keys : List Word) (steps cells frames calls : Word) (mem : Memory.Words)
    (funded : Funded table.length keys.length (allowance steps cells frames))
    (ht : Memory.Contains mem 0 table) (hk : Memory.Contains mem 4096 keys) :
    let before := Memory.start [table,keys] [] steps cells frames calls mem
    r.plan.gates before.env = some true ∧
      ∃ out, Memory.run r.plan before = some out ∧
        Memory.Contains out.mem 8192 (values table keys) ∧
        ∀ i, i < 8192 ∨ 8192 + (values table keys).length ≤ i → out.mem i = mem i := by
  have gate := (d.admitted _ _ _).mpr funded
  have fit := ((r.entry.admitted_iff _ _).mp gate).1
  have len : span (sizes [table,keys]) < 2^32 := by
    rw [d.size] at fit
    exact Nat.lt_of_le_of_lt fit (by decide)
  have readers : [table,keys].length = r.entry.provider.readers.length := d.readers.symm
  have params : ([] : List Word).length = r.entry.provider.params.length := by simp [d.params]
  have offset : r.plan.scratch = 8192 := by
    unfold Plan.scratch
    rw [show r.plan.readers = 2 from r.certificate.readers.trans d.readers,
      show r.plan.limit = 4096 from r.certificate.limit.trans d.size]
  obtain ⟨state, src, output, _, buffer, width⟩ := r.certificate.pass
    [table,keys] [] steps cells frames calls readers params
  obtain ⟨out, exec, ok, _⟩ := Memory.prepared_sound r.certificate.toPrepared
    [table,keys] [] steps cells frames calls mem len readers params fit
    (d.staged _ _ _ ht hk) src width
  refine ⟨(r.certificate.gates [table,keys] [] steps cells frames calls len readers).trans
    (congrArg some gate), out, exec, ?_, ?_⟩
  · simpa only [offset, output, d.pass] using ok.scratch
  · simpa only [offset, buffer, d.high, Memory.start] using ok.untouched

end Verified

theorem sent_iff (table keys payload : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    (result table keys b calls host).sent = some payload ↔
      Funded table.length keys.length b ∧ (∀ i ∈ keys, i.toNat < table.length) ∧
      0 < calls ∧ payload = values table keys := by
  rw [← verified.outcome, Entry.sent_iff, ← valid_iff]
  simp only [sizes, List.map_cons, List.map_nil, verified.admitted, run]
  cases valid table keys <;> simp [flag]

end Lorenz.Library.Gather
