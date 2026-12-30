import Proofs.FrameTarget

/-!
# From staged words to the exact report and metered guest outcome

The host supplies two sets of grants. The plugin budget admits the
guest. The three word arguments price the operation it models. The host
can refuse a proposed report, consuming one call credit either way.
-/
namespace Lorenz.Library.FrameTarget
open Plugin Scalar

def decision (xs : List Word) (fuel space depth : Word) (b : Budget) : Publication :=
  if Funded xs.length b then
    ((request xs fuel.toNat space.toNat depth.toNat).map Publication.offer).getD .invalid
  else .denied

theorem outcome (xs : List Word) (fuel space depth : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    entry.run [xs] [fuel,space,depth] b calls host =
      (decision xs fuel space depth b).finish calls host := by
  rw [Entry.run_publication]
  simp only [Entry.publication,sizes,List.map_cons,List.map_nil,admitted,decision]
  by_cases h : Funded xs.length b
  · rw [offer _ _ _ _ h.1]
  · simp [h]

theorem sent_iff (xs out : List Word) (fuel space depth : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    ((decision xs fuel space depth b).finish calls host).sent = some out ↔
      Funded xs.length b ∧ 0 < calls ∧ request xs fuel.toNat space.toNat depth.toNat = some out := by
  by_cases h : Funded xs.length b
  · rw [decision,ite_eq_left h,and_iff_right h]
    by_cases credit : 0 < calls <;> cases request xs fuel.toNat space.toNat depth.toNat <;>
      simp [Publication.finish,credit]
  · simp [decision,h,Publication.finish]

def used (xs : List Word) (fuel space depth : Word) : Nat :=
  ((request xs fuel.toNat space.toNat depth.toNat).getD []).length

/-- Rejection writes nothing, a returned input needs just the header,
and a transferred wire adds its exact length, at most 4096 words. -/
theorem footprint (xs : List Word) (fuel space depth : Word) (small : xs.length ≤ 4096) :
    let r := plan xs.length (xs.count 0) space.toNat
    let count := used xs fuel space depth
    count = (if 2 ≤ depth.toNat ∧ xs.length+3 ≤ space.toNat ∧ r.draw ≤ fuel.toNat then
      5 + (if 2 ≤ r.path then r.m else 0) else 0) ∧ count ≤ 4101 := by
  obtain ⟨_,width,_,_,_,_,fits⟩ := fields xs.length (xs.count 0) space.toNat small List.count_le_length
  simp only [used,request]
  split
  · simp only [Option.getD_some,Report.words,List.length_append,Report.header,
      List.length_map,List.length_cons,List.length_nil]
    split
    · rw [Frames.wire_length,← width]
      exact ⟨rfl,Nat.add_le_add_left (fits (by assumption)) 5⟩
    · exact ⟨rfl,by decide⟩
  · exact ⟨rfl,by decide⟩

/-- Actual source cells borrow the payload and exactly the proposed
report, even when no call credit remains or the host refuses it. -/
theorem borrowed (xs : List Word) (fuel space depth : Word) (b : Budget) (calls : Nat)
    (h : Funded xs.length b) :
    let live := xs.length + used xs fuel space depth
    (entry.usage [xs] [fuel,space,depth] b calls).cells = .ofGate live live := by
  rw [Entry.cells_eq _ _ _ _ _ ((admitted _ _).mpr h),peak _ _ _ _ h.1]
  simp [sizes,used]

/-- Denial permits no memory accesses. On admission, permit only the
initialized reader and the exact scratch prefix. -/
def access (xs : List Word) (fuel space depth : Word) (b : Budget) : Memory.Access :=
  if Funded xs.length b then Memory.regions deployed.plan [xs.length] (used xs fuel space depth)
  else ⟨fun _ => false,fun _ => false,fun _ _ _ => false⟩

private theorem staged {xs : List Word} {mem : Memory.Words}
    (input : Memory.Contains mem 0 xs) : Memory.Staged deployed.plan mem [xs] := by
  intro i hi
  rw [layout.count] at hi
  have : i = 0 := by omega
  subst i
  simpa [layout.base,Stream.readAt] using input

/-- The certificate permits a stricter watch on the denial path. -/
private theorem replay_for {src code ceiling} (r : Replay src code ceiling)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.entry.provider.readers.length)
    (arity : args.length = r.entry.provider.params.length)
    (loaded : r.entry.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan mem rs)
    (a : Memory.Access)
    (cover : r.entry.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers r.plan (sizes rs) (r.entry.provider.pass rs args).1.sink.high) :
    Memory.invokeMeter r.plan code mem ((sizes rs).map word) steps cells frames calls args host a =
      (some (r.entry.run rs args (allowance steps cells frames) calls.toNat host),
        (r.bill rs args steps cells frames calls).toCost) := by
  apply Prod.ext
  · rw [Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ a]
    exact r.certificate.deployed_for rs args steps cells frames calls mem host
      len count arity loaded a cover
  · exact Memory.invokeMeter_tally_for r.certificate rs args steps cells frames calls mem host
      len count arity loaded a cover

section
variable (xs : List Word) (fuel space depth steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (loaded : Funded xs.length (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- The ordinary and watched meters agree on outcome and path cost.
Every representable input length is covered, including denials for a
length above the payload limit. -/
theorem execute :
    let args := [fuel,space,depth]
    let b := allowance steps cells frames
    let charge := deployed.bill [xs] args steps cells frames calls
    let expected := (some ((decision xs fuel space depth b).finish calls.toNat host),charge.toCost)
    let go := fun a => Memory.invokeMeter deployed.plan bytes mem [word xs.length]
      steps cells frames calls args host a
    go {} = expected ∧ go (access xs fuel space depth b) = expected ∧
      charge.toCost.Le (deployed.plan.boundAt [xs.length]) ∧ charge.Fits cap := by
  let args := [fuel,space,depth]
  let b := allowance steps cells frames
  have size : span (sizes [xs]) < 2^32 := by simpa [sizes,span] using len
  have count : [xs].length = deployed.entry.provider.readers.length := by rw [layout.readers]; rfl
  have arity : args.length = deployed.entry.provider.params.length := by rw [layout.params]; rfl
  have input : entry.admitted (sizes [xs]) b = true → Memory.Staged deployed.plan mem [xs] :=
    fun gate => staged (loaded ((admitted _ _).mp gate))
  have go := replay_for deployed [xs] args steps cells frames calls mem host size count arity input
  simp only [args,outcome] at go
  refine ⟨go {} (fun _ => Memory.default_covers ..),go _ ?_,
    deployed.plan.tally_le_boundAt [xs] args steps cells frames calls,
    deployed.bounded [xs] args steps cells frames calls count⟩
  intro gate
  have ok : Funded xs.length b := (admitted _ _).mp gate
  change (access xs fuel space depth b).Covers deployed.plan (sizes [xs]) _
  rw [access,ite_eq_left ok]
  rw [peak _ _ _ _ ok.1]
  exact Memory.regions_cover ..

theorem ordinary :
    let b := allowance steps cells frames
    let expected := some ((decision xs fuel space depth b).finish calls.toNat host)
    let go := fun a => deployed.invoke mem [word xs.length] steps cells frames calls
      [fuel,space,depth] host a
    go {} = expected ∧ go (access xs fuel space depth b) = expected := by
  obtain ⟨plain,watch,_⟩ := execute xs fuel space depth steps cells frames calls mem host len loaded
  simp only [Replay.invoke,← Memory.invokeMeter_invoke,plain,watch,and_self]

theorem offered (out : List Word) :
    let b := allowance steps cells frames
    let allowed := Funded xs.length b ∧ 0 < calls.toNat ∧
      request xs fuel.toNat space.toNat depth.toNat = some out
    let sent := fun a => (deployed.invoke mem [word xs.length] steps cells frames calls
      [fuel,space,depth] host a).bind Outcome.sent
    (sent {} = some out ↔ allowed) ∧ (sent (access xs fuel space depth b) = some out ↔ allowed) := by
  obtain ⟨plain,watch⟩ := ordinary xs fuel space depth steps cells frames calls mem host len loaded
  simp only [plain,watch,Option.bind_some,sent_iff,and_self]

end
end Lorenz.Library.FrameTarget
