import Lorenz.Plugin.Pipeline.Handoff
import Lorenz.Plugin.Pipeline.Machine

/-!
# A checked pass at its assigned offsets

Reusing a provider needs the same local proof at a different address.
The producer returns the actual initialized output length to the wrapper.
This length can be smaller than the largest scratch prefix.
-/
namespace Lorenz.Plugin.Pipeline
open Memory (Words Machine Access Contains)
open Wasm (Word)

structure Passed (e : Entry) (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) (r : State) (out : Machine) : Prop where
  logical : p.body.eval rs (initial rs args steps cells frames calls) = some r
  words : r.output.reverse = (e.provider.run rs args).1
  status : r.env p.result = (e.provider.run rs args).2
  charged : ∀ a : Access, a.Covers p (sizes rs) (e.provider.pass rs args).1.sink.high →
    Memory.meter p (Memory.start rs args steps cells frames calls mem) a =
      (some out, p.body.spent rs (initial rs args steps cells frames calls))
  stored : Contains out.mem p.scratch (e.provider.run rs args).1
  count : out.env p.slots = BitVec.ofNat 32 (e.provider.run rs args).1.length
  flag : out.env p.result = (e.provider.run rs args).2
  quota : out.env 4 = calls
  kept : ∀ i, i < p.scratch → out.mem i = mem i
  finish : ∀ host, Memory.finish p out host =
    settle (e.provider.run rs args).1 (e.provider.run rs args).2 calls.toNat host

theorem pass {e : Entry} (a : Plugin.Prepared e) (place : Placement) (pages : Nat)
    (address : (a.plan.atSite place pages).scratch < 2^30)
    (space : pages ≤ 65536 ∧
      (a.plan.atSite place pages).scratch + e.provider.width e.limit ≤ pages * 16384)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word) (mem : Words)
    (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (size : span (sizes rs) ≤ e.limit)
    (loaded : Memory.Staged (a.plan.atSite place pages) mem rs)
    (layout : Memory.Separate (a.plan.atSite place pages) rs (e.provider.width e.limit)) :
    ∃ r out, Passed e (a.plan.atSite place pages) rs args steps cells frames calls mem r out := by
  have limit : e.limit < 2^32 := by
    have bound := a.plan.reader_end (r := 0) (by rw [a.readers]; exact e.positive)
      (by rw [a.dense]; trivial)
    rw [a.limit] at bound
    have := a.address
    omega
  obtain ⟨r,src,words,status,buffer,width⟩ := a.pass rs args steps cells frames calls count arity
  obtain ⟨out,_,ok,flag,quota,payload⟩ := Memory.routed_sound a place pages address space
    rs args steps cells frames calls mem (Nat.lt_of_le_of_lt size limit) count arity
    size loaded layout src width
  refine ⟨r,out,src,words,status,?_,?_,?_,flag.trans status,quota,
    fun i h => ok.untouched i (.inl h),?_⟩
  · rw [← buffer]
    exact ok.charged
  · rw [← words]
    exact ok.scratch
  · rw [← words,List.length_reverse,State.output,Stream.Sink.length_eq,← ok.count]
    simp
  · intro host
    simp only [Memory.finish, settle_eq, Plan.atSite] at *
    simp only [flag,status,quota,payload,words]
    by_cases h : calls.toNat = 0
    · simp [h]
    · simp [h,Nat.pos_of_ne_zero h]

end Lorenz.Plugin.Pipeline
