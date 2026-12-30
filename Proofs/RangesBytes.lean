import Proofs.Ranges
import Proofs.RangeReplay
import Lorenz.Plugin.Publication

/-!
# Published counts from the submitted interval counter

The host stages three prefixes at offsets measured in words. The gate
can deny a request before any reader is loaded. An admitted request
writes one scratch word per pair, even if a validation check failed.
-/
namespace Lorenz.Library.Ranges
open Plugin Scalar

/-- The deployed body calls the checked search export inside the zip. -/
theorem checked : deployed.entry.provider.body = body := by kernel_rfl

abbrev Funded (t l h : Nat) (b : Budget) : Prop :=
  max t (max l h) ≤ 4096 ∧ 10*t + min l h*(8*Loan.bits t + 36) + 16 ≤ b.steps ∧
    t+l+h+min l h ≤ b.cells ∧ 1 ≤ b.frames

theorem admitted (t l h : Nat) (b : Budget) :
    deployed.entry.admitted [t,l,h] b = true ↔ Funded t l h b := by
  rw [Entry.admitted,signature.1,price]
  simp [Funded,span]

/-- The quoted cell count is exact for every admitted request. The
plugin writes a word per complete pair even if validation fails. -/
theorem cells (times lows highs : List Word) (b : Budget) (calls : Nat)
    (paid : Funded times.length lows.length highs.length b) :
    let q := deployed.entry.quote [times.length,lows.length,highs.length]
    (deployed.entry.usage [times,lows,highs] [] b calls).cells = .ofGate q.cells q.cells := by
  obtain ⟨_,readers,params,_⟩ := signature
  have gate : deployed.entry.admitted (sizes [times,lows,highs]) b = true :=
    (admitted _ _ _ b).mpr paid
  rw [Entry.cells_eq _ _ _ _ _ gate, peak _ checked readers params,price]
  simp [sizes,Nat.add_assoc]

private instance validDecidable (times lows highs : List Word) :
    Decidable (Valid times lows highs) := by
  unfold Valid Search.Sorted
  infer_instance

def decision (times lows highs : List Word) (b : Budget) : Publication :=
  if Funded times.length lows.length highs.length b then
    if Valid times lows highs then .offer (payload times lows highs) else .invalid
  else .denied

theorem outcome (times lows highs : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    deployed.entry.run [times,lows,highs] [] b calls host =
      (decision times lows highs b).finish calls host := by
  rw [Entry.run_publication]
  simp only [Entry.publication,sizes,List.map_cons,List.map_nil,admitted,decision]
  by_cases h : Funded times.length lows.length highs.length b
  · have small := h.1
    obtain ⟨_,readers,params,_⟩ := signature
    obtain ⟨good,bad⟩ := run _ checked readers params times lows highs
      (by omega) (by omega) (by omega)
    by_cases valid : Valid times lows highs
    · simp [Entry.offer,valid,good valid]
    · simp [Entry.offer,valid,bad valid]
  · simp [h]

theorem sent_iff (times lows highs out : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    ((decision times lows highs b).finish calls host).sent = some out ↔
      Funded times.length lows.length highs.length b ∧ Valid times lows highs ∧
      0 < calls ∧ out = payload times lows highs := by
  rw [decision]
  by_cases h : Funded times.length lows.length highs.length b
  · rw [ite_eq_left h,and_iff_right h]
    by_cases valid : Valid times lows highs
    · rw [ite_eq_left valid,and_iff_right valid]
      by_cases credit : 0 < calls <;> simp [Publication.finish,credit]
      exact eq_comm
    · simp [valid,Publication.finish]
  · simp [h,Publication.finish]

private theorem staged {p : Plan} {mem : Memory.Words} {times lows highs : List Word}
    (readers : p.readers = 3) (lim : p.limit = 4096) (layout : p.placement = .dense)
    (loaded : Memory.Contains mem 0 times ∧ Memory.Contains mem 4096 lows ∧
      Memory.Contains mem 8192 highs) : Memory.Staged p mem [times,lows,highs] := by
  intro i hi
  rw [readers] at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · simpa [Plan.base,layout,Stream.readAt] using loaded.1
  · simpa [Plan.base,layout,Stream.readAt,lim] using loaded.2.1
  · simpa [Plan.base,layout,Stream.readAt,lim] using loaded.2.2

/-- One page holds three equal reservations and the result. The scratch
offset and reader stride are measured in words. -/
theorem layout :
    deployed.certificate.bill = cap ∧ deployed.plan.readers = 3 ∧
    deployed.plan.limit = 4096 ∧ deployed.plan.placement = .dense ∧
    deployed.plan.scratch = 12288 := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

section
variable (times lows highs : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (ht : times.length < 2^32) (hl : lows.length < 2^32) (hh : highs.length < 2^32)
    (loaded : Funded times.length lows.length highs.length (allowance steps cells frames) →
      Memory.Contains mem 0 times ∧ Memory.Contains mem 4096 lows ∧ Memory.Contains mem 8192 highs)
include ht hl hh loaded

/-- The ordinary guest and the guest restricted to exactly the initialized
inputs and the used output prefix give the same answer and instruction bill.
A host refusal still counts as a publication attempt. -/
theorem execute :
    let ns := [times.length,lows.length,highs.length]
    let charge := deployed.bill [times,lows,highs] [] steps cells frames calls
    let result := (decision times lows highs (allowance steps cells frames)).finish calls.toNat host
    let expected := (some result,charge.toCost)
    let go := fun a => Memory.invokeMeter deployed.plan bytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames calls [] host a
    go {} = expected ∧
      go (Memory.regions deployed.plan ns (min lows.length highs.length)) = expected ∧
      charge.toCost.Le (deployed.plan.boundAt ns) ∧ charge.Fits cap := by
  obtain ⟨_,readers,params,_⟩ := signature
  obtain ⟨_,n,size,dense,_⟩ := layout
  obtain ⟨plain,watch,bound,fits⟩ := deployed.metered [times,lows,highs] [] steps cells frames
    calls mem host (by simp [sizes,span]; omega) (by rw [readers]; rfl) (by rw [params]; rfl) (by
      intro ok
      exact staged n size dense
        (loaded ((admitted _ _ _ _).mp ok)))
  rw [outcome] at plain
  rw [outcome,peak _ checked readers params] at watch
  exact ⟨plain,watch,bound,fits⟩

/-- The only possible offer is the ordered list of inclusive interval
counts. A valid empty batch still requires one call token. -/
theorem offered (out : List Word) :
    let ns := [times.length,lows.length,highs.length]
    let allowed := Funded times.length lows.length highs.length (allowance steps cells frames) ∧
      Valid times lows highs ∧ 0 < calls.toNat ∧ out = payload times lows highs
    let sent := fun a => (deployed.invoke mem (ns.map (BitVec.ofNat 32)) steps cells frames calls
        [] host a).bind Outcome.sent
    (sent {} = some out ↔ allowed) ∧
      (sent (Memory.regions deployed.plan ns (min lows.length highs.length)) = some out ↔ allowed) := by
  obtain ⟨plain,watch,_⟩ := execute times lows highs steps cells frames calls mem host ht hl hh loaded
  simp only [Replay.invoke,← Memory.invokeMeter_invoke,plain,watch,Option.bind_some,sent_iff,and_self]

end

end Lorenz.Library.Ranges
