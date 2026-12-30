import Proofs.FrequenciesUsage

/-!
# Frequency queries from the two checked binaries

Each invocation may start with different scratch. The caller must
initialize the two input prefixes only when that invocation is funded.
-/
namespace Lorenz.Library.Frequencies
open Plugin Scalar

abbrev Loaded (mem : Memory.Words) (events indexes : List Word) :=
  Memory.Contains mem 0 events ∧ Memory.Contains mem 8064 indexes

private theorem staged {p : Plan} {events indexes : List Word} {mem : Memory.Words}
    (count : p.readers = 2) (first : p.base 0 = 0) (second : p.base 1 = 8064)
    (loaded : Loaded mem events indexes) : Memory.Staged p mem [events,indexes] := by
  intro i hi
  rw [count] at hi
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · simpa [first,Stream.readAt] using loaded.1
  · simpa [second,Stream.readAt] using loaded.2

/-- All bins remain live while the gather pass reads them. The final
prefix contains one word per hit, even on a rejected batch. -/
def access (events indexes : List Word) : Chain.Watch :=
  ⟨Memory.regions table.plan.first [events.length] events.length,
    Memory.regions table.plan.last [events.length,indexes.length] (hits events indexes).length⟩

theorem watched (events indexes : List Word) (small : events.length < 2^32) :
    indexed.watch table.plan [events,indexes] [] = access events indexes := by
  simp [Chain.watch,access,layout.cut,layout.splitAt,layout.first,layout.last,
    Histogram.run,Histogram.peak,Gather.peak,gather_values _ _ small,payload,sizes]

/-- The rescan writes a private result for every query. The gather
writes strictly fewer results precisely when there is an invalid key. -/
theorem fewer (events indexes : List Word) :
    (hits events indexes).length < indexes.length ↔
      ∃ i ∈ indexes, events.length ≤ i.toNat := by
  simp [hits,List.length_filter_lt_length_iff_exists]

section
variable (events indexes : List Word) (steps cells frames credits : Word)
    (host : List Word → Bool) (n : events.length < 2^32) (q : indexes.length < 2^32)
include n q

theorem indexed_execute (mem : Memory.Words)
    (loaded : Funded indexedPrice events.length indexes.length (allowance steps cells frames) →
      Loaded mem events indexes) :
    let ns := [events.length,indexes.length]
    let bill := table.plan.tally [events,indexes] [] steps cells frames credits
    let out := result indexedPrice events indexes (allowance steps cells frames) credits.toNat host
    let go := fun w => Chain.invokeMeter table.plan indexedBytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames credits [] host w
    go {} = (some out,bill) ∧ go (access events indexes) = (some out,bill) ∧
      bill.Le (table.certificate.boundAt ns) ∧
      (table.certificate.boundAt ns).Le indexedCap.toCost := by
  obtain ⟨plain,guarded,bounds⟩ := table.metered [events,indexes] [] steps cells frames credits
    mem host (by simp [sizes,span]; omega) layout.readers.symm layout.params.symm (by
      intro gate
      exact staged layout.gateReaders layout.events layout.indexes
        (loaded ((indexed_admitted ..).mp gate)))
  rw [indexed_run] at plain
  rw [indexed_run,watched _ _ n] at guarded
  exact ⟨plain,guarded,bounds⟩

theorem scan_execute (mem : Memory.Words)
    (loaded : Funded scanPrice events.length indexes.length (allowance steps cells frames) →
      Loaded mem events indexes) :
    let ns := [events.length,indexes.length]
    let bill := direct.bill [events,indexes] [] steps cells frames credits
    let out := result scanPrice events indexes (allowance steps cells frames) credits.toNat host
    let go := fun w => Memory.invokeMeter direct.plan scanBytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames credits [] host w
    go {} = (some out,bill.toCost) ∧
      go (Memory.regions direct.plan ns indexes.length) = (some out,bill.toCost) ∧
      bill.toCost.Le (direct.plan.boundAt ns) ∧ bill.Fits scanCap := by
  have readers : direct.entry.provider.readers.length = 2 := by rw [layout.scanReaders]; rfl
  obtain ⟨plain,guarded,bounds⟩ := direct.metered [events,indexes] [] steps cells frames credits
    mem host (by simp [sizes,span]; omega) readers.symm (by rw [layout.scanParams]; rfl) (by
      intro gate
      exact staged layout.scanInputs layout.scanEvents layout.scanIndexes
        (loaded ((scan_admitted ..).mp gate)))
  rw [scan_run] at plain
  rw [scan_run,rescan_peak _ _ n] at guarded
  exact ⟨plain,guarded,bounds⟩

variable (left right : Memory.Words)
    (a : Funded indexedPrice events.length indexes.length (allowance steps cells frames) →
      Loaded left events indexes)
    (b : Funded scanPrice events.length indexes.length (allowance steps cells frames) →
      Loaded right events indexes)
include a b

/-- The status and optional host payload agree exactly when the two
gates agree. Both may deny. Only one may fit a constrained deployment. -/
theorem same :
    let ns := [BitVec.ofNat 32 events.length,BitVec.ofNat 32 indexes.length]
    let paid := fun p => Funded p events.length indexes.length (allowance steps cells frames)
    table.invoke left ns steps cells frames credits [] host =
        direct.invoke right ns steps cells frames credits [] host ↔
      (paid indexedPrice ↔ paid scanPrice) := by
  have x := (indexed_execute events indexes steps cells frames credits host n q left a).1
  have y := (scan_execute events indexes steps cells frames credits host n q right b).1
  simp only [Chain.Replay.invoke,Replay.invoke,← Memory.invokeMeter_invoke,List.map_cons,
    List.map_nil] at x y ⊢
  rw [x,y,Option.some.injEq,← indexed_run,← scan_run,equivalent]

/-- For either checked module, every attempted publication gives the
exact natural occurrence counts, in order, even on host refusal. -/
theorem published (out : List Word)
    (sent :
      let ns := [BitVec.ofNat 32 events.length,BitVec.ofNat 32 indexes.length]
      (table.invoke left ns steps cells frames credits [] host).bind Outcome.sent = some out ∨
      (direct.invoke right ns steps cells frames credits [] host).bind Outcome.sent = some out) :
    out.map BitVec.toNat = indexes.map (fun i => events.count i) := by
  have x := (indexed_execute events indexes steps cells frames credits host n q left a).1
  have y := (scan_execute events indexes steps cells frames credits host n q right b).1
  simp only [List.map_cons,List.map_nil] at x y
  simp only [Chain.Replay.invoke,Replay.invoke,← Memory.invokeMeter_invoke,x,y,
    Option.bind_some] at sent
  exact sent.elim (fun h => counts h) (fun h => counts h)

end
end Lorenz.Library.Frequencies
