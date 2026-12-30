import Proofs.TelemetryReplay

/-!
# From borrowed timestamp words to a metered host call

A denied request needs no initialized inputs. On admission the host
supplies three prefixes. The second pass runs only after validation.
-/
namespace Lorenz.Library.Telemetry
open Plugin Scalar

private theorem staged {mem : Memory.Words} {times lows highs : List Word}
    (loaded : Memory.Contains mem 0 times ∧ Memory.Contains mem 15744 lows ∧
      Memory.Contains mem 15872 highs) : Memory.Staged deployed.plan.gate mem [times,lows,highs] := by
  intro i hi
  rw [layout.readers] at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · simpa [layout.times,Stream.readAt] using loaded.1
  · simpa [layout.lows,Stream.readAt] using loaded.2.1
  · simpa [layout.highs,Stream.readAt] using loaded.2.2

/-- Permit one count per complete pair. On success, the encoder may
read only those counts and write exactly twice that many words. -/
def access (times lows highs : List Word) : Pipeline.Watch :=
  let n := min lows.length highs.length
  Memory.regions deployed.plan.first [times.length,lows.length,highs.length] n ::
    if Ranges.Valid times lows highs then [Memory.regions deployed.plan.last [n] (2*n)] else []

theorem watched (times lows highs : List Word)
    (ht : times.length < 2^32) (hl : lows.length < 2^32) (hh : highs.length < 2^32) :
    pipeline.watch deployed.plan [times,lows,highs] [] = access times lows highs := by
  obtain ⟨good,bad⟩ := counted times lows highs ht hl hh
  rw [Pipeline.watch,signature.shape,layout.route]
  simp only [Pipeline.regions,Pipeline.Region.access,List.map_cons,
    signature.names,List.length_cons,List.length_nil,List.take_succ_cons,
    List.drop_succ_cons,List.take_nil,List.drop_nil,count_peak]
  by_cases valid : Ranges.Valid times lows highs
  · simp [access,valid,good valid,encoded_peak,sizes,Ranges.payload,
      Pipeline.Image.first,Pipeline.Image.last,Pipeline.Route.start,Pipeline.Region.access]
  · simp [access,valid,bad valid,sizes,Pipeline.Image.first]

section
variable (times lows highs : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (ht : times.length < 2^32) (hl : lows.length < 2^32) (hh : highs.length < 2^32)
    (loaded : Funded times.length lows.length highs.length (allowance steps cells frames) →
      Memory.Contains mem 0 times ∧ Memory.Contains mem 15744 lows ∧
      Memory.Contains mem 15872 highs)
include ht hl hh loaded

/-- Both the ordinary module and a module watched on every access
produce the source outcome at the same cost. The path fits the request
bound, which in turn fits the checked deployment. -/
theorem execute :
    let ns := [times.length,lows.length,highs.length]
    let bill := deployed.plan.tally [times,lows,highs] [] steps cells frames calls
    let result := (decision times lows highs (allowance steps cells frames)).finish calls.toNat host
    let go := fun w => Pipeline.invokeMeter deployed.plan bytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames calls [] host w
    go [] = (some result,bill) ∧ go (access times lows highs) = (some result,bill) ∧
      bill.Le (deployed.certificate.boundAt ns) ∧ (deployed.certificate.boundAt ns).Le cap.toCost := by
  have pin : deployed.client.parsed = pipeline := rfl
  obtain ⟨plain,watch,bounds⟩ := deployed.metered [times,lows,highs] []
    steps cells frames calls mem host
    (by simp [sizes,span]; omega) (by rw [pin,signature.readers]; rfl)
    (by rw [pin,signature.params]; rfl) (by
      rw [pin]
      intro ok
      exact staged (loaded ((admitted ..).mp ok)))
  simp only [pin,outcome,watched _ _ _ ht hl hh] at plain watch
  exact ⟨plain,watch,bounds⟩

/-- A funded, valid batch needs one credit for the attempt, even for
an empty reply or a payload refused by the host. Other batches send nothing. -/
theorem offered (out : List Word) :
    let ns := [times.length,lows.length,highs.length]
    let allowed := Funded times.length lows.length highs.length (allowance steps cells frames) ∧
      Ranges.Valid times lows highs ∧ 0 < calls.toNat ∧ out = payload times lows highs
    let sent := fun w => (deployed.invoke mem (ns.map (BitVec.ofNat 32)) steps cells frames calls
      [] host w).bind Outcome.sent
    (sent [] = some out ↔ allowed) ∧ (sent (access times lows highs) = some out ↔ allowed) := by
  obtain ⟨plain,watch,_⟩ := execute times lows highs steps cells frames calls mem host ht hl hh loaded
  simp only [Pipeline.Replay.invoke,plain,watch,Option.bind_some,sent_iff,and_self]

/-- Decoding the actual host payload recovers the inclusive natural
counts in query order, including zero for reversed endpoints. -/
theorem decoded (out : List Word)
    (sent : (deployed.invoke mem
      [BitVec.ofNat 32 times.length,BitVec.ofNat 32 lows.length,BitVec.ofNat 32 highs.length]
      steps cells frames calls [] host).bind Outcome.sent = some out) :
    out.length = 2*lows.length ∧ (∀ x ∈ out, x.toNat < 256) ∧
      decode out = some (lows.zipWith (Search.intervalCount times) highs) := by
  have ok := (offered times lows highs steps cells frames calls mem host ht hl hh loaded out).1.mp sent
  exact recovered ((sent_iff _ _ _ _ _ _ host).mpr ok)

end
end Lorenz.Library.Telemetry
