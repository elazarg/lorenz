import Lorenz.Plugin.Mixed.Address

/-!
# Deployment with byte readers and word scratch

The guest starts in byte-addressed memory. The pass uses the element
view `expand`. Its final memory is projected back to bytes, and publication
reads little-endian words at the aligned address actually sent to the
host. The projection describes the final state, without adding a copy
to the guest instruction count.

A denial leaves the entire memory unchanged. An admitted pass may have
written a longer prefix of scratch than it offers, even when it makes no
host call. The bound on modified bytes uses the pass's high-water mark.
-/
namespace Lorenz.Plugin.Mixed
open Wasm (Word Cost)
open Memory (Access Machine)
open Packed (Bytes)

structure Receipt where
  outcome : Outcome
  memory : Bytes

/-- Scratch is visible to the host even if the flag or call test fails.
Only a successful test of both permits a call with that payload. -/
def publish (p : Plan) (old : Bytes) (m : Machine) (host : List Word → Bool) : Receipt :=
  let post := commit p old m.mem
  let result : Outcome :=
    if m.env p.result = 0 then ⟨1,none⟩
    else if (m.env 4).toNat = 0 then ⟨2,none⟩
    else
      let addr := BitVec.ofNat 32 (Packing.byteInput.scratch p)
      let words := slice post addr.toNat (m.env p.slots).toNat
      ⟨if host words then 4 else 3,some words⟩
  ⟨result,post⟩

theorem publish_eq (p : Plan) (old : Bytes) (m : Machine) (host : List Word → Bool)
    (small : p.scratch < 2^30) (fits : (m.env p.slots).toNat ≤ p.capacity) :
    (publish p old m host).outcome = Memory.finish p m host := by
  rw [finish_eq p m host small]
  simp only [publish,finish,offset_exact p small,slice_commit p old m.mem fits,
    Nat.sub_self,Nat.zero_div,Nat.add_zero]

def run (p : Plan) (bytes : ByteArray) (mem : Bytes) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Receipt := do
  let .ok () := readWith .byteInput p bytes | none
  let m := Memory.fromWords (expand p mem) lens steps cells frames calls args
  if ← p.gates m.env then return publish p mem (← Memory.run p m access) host
  else return ⟨⟨0,none⟩,mem⟩

def invoke (p : Plan) (bytes : ByteArray) (mem : Bytes) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Outcome :=
  (run p bytes mem lens steps cells frames calls args host access).map Receipt.outcome

/-- Replacing an input shift by a mask leaves the address computation at
three operations. Scratch loads and stores keep their original word width.
The logical dispatch accounts for every gate and the terminal call. -/
def invokeMeter (p : Plan) (bytes : ByteArray) (mem : Bytes) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Outcome × Cost :=
  match readWith .byteInput p bytes with
  | .error _ => (none,Memory.zero)
  | .ok () => Memory.dispatch p (Memory.fromWords (expand p mem) lens steps cells frames calls args)
      host access

/-- The live output lies inside the prefix written. Bytes outside the
prefix, including alignment padding and the entire input, are unchanged. -/
structure Stored (p : Plan) (old post : Bytes) (words : List Word) (high : Nat) : Prop where
  live : words.length ≤ high
  fits : high ≤ p.capacity
  contents : slice post (Packing.byteInput.scratch p) words.length = words
  stable : ∀ i, i < Packing.byteInput.scratch p ∨ Packing.byteInput.scratch p + 4*high ≤ i →
    post i = old i

theorem Stored.bounds {p : Plan} {old post : Bytes} {words : List Word} {high : Nat}
    (s : Stored p old post words high) :
    let ptr := Packing.byteInput.scratch p
    ptr % 4 = 0 ∧ ptr + 4 * words.length ≤ ptr + 4 * high ∧
      ptr + 4 * high ≤ Packing.byteInput.pages p * 65536 :=
  ⟨aligned p,Nat.add_le_add_left (Nat.mul_le_mul_left _ s.live) _,
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ s.fits) _) (pages_bounds p).1⟩

/-- Reading a published word at its physical byte address recovers all
32 bits. Even the last word has four bytes in the declared memory. -/
theorem Stored.word {p : Plan} {old post : Bytes} {words : List Word} {high i : Nat}
    {x : Word} (s : Stored p old post words high) (hit : words[i]? = some x) :
    let addr := Packing.byteInput.scratch p + 4 * i
    load32 post addr = x ∧ addr % 4 = 0 ∧ addr + 4 ≤ Packing.byteInput.pages p * 65536 := by
  have live := (List.getElem?_eq_some_iff.mp hit).choose
  have read : (slice post (Packing.byteInput.scratch p) words.length)[i]? = some x := by
    rwa [s.contents]
  rw [slice,List.getElem?_map,List.getElem?_range live,Option.map_some] at read
  obtain ⟨align,inside,room⟩ := s.bounds
  dsimp only
  exact ⟨Option.some.inj read,by omega,by omega⟩

def After (p : Plan) (e : Entry) (rs : Stream.Readers) (args : List Word)
    (b : Budget) (old post : Bytes) : Prop :=
  if e.admitted (sizes rs) b then
    Stored p old post (e.provider.run rs args).1 (e.provider.pass rs args).1.sink.high
  else post = old

/-- All input reservations and alignment padding survive the invocation,
including uninitialized gaps between readers. -/
theorem After.before_scratch {p : Plan} {e : Entry} {rs : Stream.Readers} {args : List Word}
    {b : Budget} {old post : Bytes} {i : Nat} (state : After p e rs args b old post)
    (before : i < Packing.byteInput.scratch p) : post i = old i := by
  unfold After at state
  split at state
  · exact state.stable i (.inl before)
  · rw [state]

/-- Refusal and acceptance expose the same offered words in memory. -/
theorem After.sent {p : Plan} {e : Entry} {rs : Stream.Readers} {args : List Word}
    {b : Budget} {old post : Bytes} {calls : Nat} {host : List Word → Bool} {xs : List Word}
    (state : After p e rs args b old post) (offered : (e.run rs args b calls host).sent = some xs) :
    Stored p old post xs (e.provider.pass rs args).1.sink.high := by
  obtain ⟨gate,_,_,rfl⟩ := (e.sent_iff rs args b calls host xs).mp offered
  rwa [After,ite_eq_left gate] at state

private theorem admitted {e : Entry} (c : Prepared e)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Bytes) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (size : Within (sizes rs) e.limit e.caps)
    (loaded : Memory.Staged c.plan (expand c.plan mem) rs) :
    let m := Memory.start rs args steps cells frames calls (expand c.plan mem)
    let used := (e.provider.pass rs args).1.sink.high
    let src := e.provider.run rs args
    ∃ out : Machine,
      Stored c.plan mem (commit c.plan mem out.mem) src.1 used ∧
      (out.env c.plan.slots).toNat ≤ c.plan.capacity ∧
      Memory.finish c.plan out host = settle src.1 src.2 calls.toNat host ∧
      ∀ a : Access, a.Covers c.plan (sizes rs) used →
        (Memory.meter c.plan m a).1 = some out := by
  obtain ⟨r,pass,data,flag,buffer,_⟩ := c.pass rs args steps cells frames calls count arity size
  obtain ⟨out,_,ok,result,quota,payload⟩ := Memory.prepared_sound c rs args steps cells frames
    calls (expand c.plan mem) len count arity size loaded pass buffer
  have high : r.sink.high ≤ c.plan.capacity := by
    rw [buffer]
    exact (layout c rs args count size).used
  have live : r.output.reverse.length ≤ r.sink.high := by
    rw [List.length_reverse,State.output,r.sink.length_eq]
    exact r.sink.bounded
  dsimp only
  refine ⟨out,?_,?_,?_,?_⟩
  · rw [← data,← buffer]
    refine ⟨live,high,?_,?_⟩
    · rw [slice_commit _ _ _ (Nat.le_trans live high)]
      exact ok.scratch.slice_eq
    · intro i outside
      exact commit_stable c.plan mem out.mem (fun j hj => ok.untouched j (.inr hj)) outside
  · rw [ok.count]
    exact Nat.le_trans r.sink.bounded high
  · simp only [Memory.finish,result,quota,payload,data,flag,settle_eq]
    by_cases empty : calls.toNat = 0
    · simp [empty]
    · simp [empty,Nat.pos_of_ne_zero empty]
  · intro a cover
    rw [← buffer] at cover
    exact congrArg Prod.fst (ok.charged a cover)

section
variable {e : Entry} {bytes : ByteArray} (c : Certificate e bytes .byteInput)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Bytes) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged c.plan (expand c.plan mem) rs)
include len count arity loaded

/-- A single physical receipt works for every covering access watch.
On a denied request even a watch that forbids all access suffices. -/
theorem physical :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let used := (e.provider.pass rs args).1.sink.high
    let b := allowance steps cells frames
    let cost := c.plan.tally rs args steps cells frames calls
    ∃ receipt : Receipt, receipt.outcome = e.run rs args b calls.toNat host ∧
      After c.plan e rs args b mem receipt.memory ∧
      ∀ a : Access, (e.admitted (sizes rs) b = true → a.Covers c.plan (sizes rs) used) →
        run c.plan bytes mem lens steps cells frames calls args host a = some receipt ∧
        invokeMeter c.plan bytes mem lens steps cells frames calls args host a =
          (some receipt.outcome,cost) := by
  let m := Memory.start rs args steps cells frames calls (expand c.plan mem)
  have gate : c.plan.gates m.env =
      some (e.admitted (sizes rs) (allowance steps cells frames)) :=
    c.gates rs args steps cells frames calls len count
  have fee := Memory.dispatch_tally c.toPrepared rs args steps cells frames calls (expand c.plan mem)
    host len count arity loaded
  dsimp only
  cases permit : e.admitted (sizes rs) (allowance steps cells frames) with
  | false =>
    refine ⟨⟨⟨0,none⟩,mem⟩,by simp [Entry.run,permit],by simp [After,permit],?_⟩
    intro a cover
    rw [run,invokeMeter,c.parsed,Memory.fromWords_start]
    refine ⟨?_,Prod.ext ?_ (fee a (by rwa [permit]))⟩ <;>
      simp only [Memory.dispatch,Memory.gateMeter_gates,bind,m] at gate ⊢ <;>
      simp [gate,permit]
  | true =>
    obtain ⟨out,data,width,reply,paid⟩ := admitted c.toPrepared rs args steps cells frames calls
      mem host len count arity ((e.admitted_iff _ _).mp permit).1 (loaded permit)
    have publishOK := publish_eq c.plan mem out host c.address width
    refine ⟨publish c.plan mem out host,?_,?_,?_⟩
    · rw [publishOK,reply,Entry.run,ite_eq_left permit]
    · rw [After,ite_eq_left permit]
      exact data
    · intro a cover
      have charge := paid a (cover rfl)
      have ran := (Memory.meter_run _ _ a).symm.trans charge
      rw [run,invokeMeter,c.parsed,Memory.fromWords_start]
      refine ⟨?_,Prod.ext ?_ (fee a (by rwa [permit]))⟩ <;>
        simp only [Memory.dispatch,Memory.gateMeter_gates,bind,m] at gate ⊢ <;>
        simp only [gate,permit,ite_true,Option.bind_some,charge,ran,publishOK,pure]

theorem deployed_for (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let expected := some (e.run rs args (allowance steps cells frames) calls.toNat host)
    invoke c.plan bytes mem lens steps cells frames calls args host a = expected ∧
    invokeMeter c.plan bytes mem lens steps cells frames calls args host a =
      (expected,c.plan.tally rs args steps cells frames calls) := by
  obtain ⟨receipt,eq,_,valid⟩ := physical c rs args steps cells frames calls mem host
    len count arity loaded
  obtain ⟨ran,cost⟩ := valid a cover
  dsimp only
  rw [invoke,ran,Option.map_some,cost,eq]
  exact ⟨rfl,rfl⟩

/-- Under ordinary memory and under the watch that checks every read,
store and pending update, the decoded guest and the exact meter recover
the same source outcome. Both the path and request ceilings fit. -/
theorem deployed :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    let used := (e.provider.pass rs args).1.sink.high
    let expected := some (e.run rs args (allowance steps cells frames) calls.toNat host)
    let cost := c.plan.tally rs args steps cells frames calls
    let agree := fun a =>
      invoke c.plan bytes mem lens steps cells frames calls args host a = expected ∧
      invokeMeter c.plan bytes mem lens steps cells frames calls args host a = (expected,cost)
    agree {} ∧ agree (Memory.regions c.plan (sizes rs) used) ∧
    cost.Le (c.plan.boundAt (sizes rs)) ∧ (c.plan.boundAt (sizes rs)).Le c.deployment.toCost := by
  have ok := deployed_for c rs args steps cells frames calls mem host len count arity loaded
  exact ⟨ok {} (fun _ => Memory.default_covers ..),ok _ (fun _ => Memory.regions_cover ..),
    c.plan.tally_le_boundAt ..,c.boundAt_le_deployment _ (by simpa using count)⟩

end

end Lorenz.Plugin.Mixed
