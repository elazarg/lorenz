import Proofs.ReceiveBytes
import Lorenz.Plugin.Compare

/-!
# Which messages reach the host?

Both submitted binaries have the same authorization rule. The
cheaper worst-case path of the replacement changes its machine bill.
It leaves even denials alone.
-/
namespace Lorenz.Library.Receive
open Frames Plugin
open Wasm (Word)

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 4096 ∧ 8*n + 11 ≤ b.steps ∧ 2*n ≤ b.cells ∧ 1 ≤ b.frames

def result (wire : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) : Outcome :=
  if Funded wire.length b then settle (decode wire).1 (decode wire).2 calls host
  else ⟨0,none⟩

theorem framed (payload : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    result (frame payload) b calls host =
      if Funded (frame payload).length b then
        if 0 < calls then ⟨if host payload then 4 else 3,some payload⟩ else ⟨2,none⟩
      else ⟨0,none⟩ := by
  simp [result,decode_frame,settle_eq]

theorem malformed (wire : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool)
    (invalid : ∀ payload, wire ≠ frame payload) :
    result wire b calls host = if Funded wire.length b then ⟨1,none⟩ else ⟨0,none⟩ := by
  have failed := (rejects_iff wire).mpr (by simpa only [encode_eq] using invalid)
  simp [result,failed,settle_eq]

theorem sent_iff (wire payload : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (result wire b calls host).sent = some payload ↔
      Funded wire.length b ∧ 0 < calls ∧ wire = frame payload := by
  by_cases ok : ∃ p, wire = frame p
  · obtain ⟨p,rfl⟩ := ok
    rw [framed, ← decode_iff, decode_frame]
    split
    · split <;> simp_all
      rintro rfl
      assumption
    · simp_all
  · have bad := not_exists.mp ok
    rw [malformed _ _ _ _ bad]
    split <;> simp [bad payload]

structure Decoder {src bytes cap} (r : Replay src bytes cap) : Prop where
  readers : r.entry.provider.readers.length = 1
  params : r.entry.provider.params = []
  quote : ∀ n, r.entry.quote [n] = ⟨8*n+11,n+n,1⟩
  size : r.entry.limit = 4096
  uniform : r.entry.caps = []
  decode_eq : ∀ xs, r.entry.provider.run [xs] [] = decode xs
  peak_eq : ∀ xs, (r.entry.provider.pass [xs] []).1.sink.high = (decode xs).1.length

theorem original_ok : Decoder original := ⟨count,arity,price,limit,by kernel_rfl,run,peak⟩
theorem replacement_ok : Decoder replacement :=
  ⟨fast_count,fast_arity,fast_price,fast_limit,by kernel_rfl,
    fun xs => (fast_run xs).trans (fast_eq xs),fast_high⟩

namespace Decoder
variable {src bytes cap} {r : Replay src bytes cap} (d : Decoder r)
include d

theorem admitted (n : Nat) (b : Budget) : r.entry.admitted [n] b = true ↔ Funded n b := by
  rw [Entry.admitted,d.size,d.uniform,d.quote]
  by_cases size : n ≤ 4096 <;> simp [Within,Funded,size,Nat.two_mul,span]

theorem outcome (wire : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    r.entry.run [wire] [] b calls host = result wire b calls host := by
  simp only [Entry.run,sizes,List.map_cons,List.map_nil,d.admitted,d.decode_eq,result]

/-- The ordinary execution and an execution trapped on any access
outside the observed prefixes give the same answer. No assumption
about previous contents of scratch or host acceptance is needed. -/
theorem receive (wire : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : wire.length < 2^32)
    (staged : Funded wire.length (allowance steps cells frames) → Memory.Contains mem 0 wire) :
    let expected := some (result wire (allowance steps cells frames) calls.toNat host)
    let go := fun a => r.invoke mem [BitVec.ofNat 32 wire.length] steps cells frames calls [] host a
    go {} = expected ∧ go (Memory.regions r.plan [wire.length] (decode wire).1.length) = expected := by
  have proof := r.run [wire] [] steps cells frames calls mem host
    (by simpa [sizes,span] using len) (by simp [d.readers]) (by simp [d.params]) (by
      intro funded i hi
      rw [show r.plan.readers = 1 from r.certificate.readers.trans d.readers] at hi
      have : i = 0 := by omega
      subst i
      simpa [Plan.base,show r.plan.placement = .dense from r.certificate.dense,Stream.readAt] using staged ((d.admitted wire.length _).mp funded))
  simpa only [sizes,List.map_cons,List.map_nil,d.outcome,d.peak_eq] using proof

end Decoder

/-- Replay the optional relinking check in the kernel. This comparison
uses the two linked bodies directly and needs no framing specification. -/
theorem agreement : original.entry.Agrees replacement.entry :=
  ((Entry.compareGates (a := original.entry) (b := replacement.entry)
    (by decide +kernel)).toOption.get (by decide +kernel)).down

/-- The two deployments can even start with different stale scratch. -/
theorem swap (wire : List Word) (steps cells frames calls : Word)
    (left right : Memory.Words) (host : List Word → Bool)
    (len : wire.length < 2^32)
    (staged : Funded wire.length (allowance steps cells frames) →
      Memory.Contains left 0 wire ∧ Memory.Contains right 0 wire) :
    original.invoke left [BitVec.ofNat 32 wire.length] steps cells frames calls [] host =
    replacement.invoke right [BitVec.ofNat 32 wire.length] steps cells frames calls [] host :=
  (original_ok.receive wire steps cells frames calls left host len (fun h => (staged h).1)).1.trans
    (replacement_ok.receive wire steps cells frames calls right host len (fun h => (staged h).2)).1.symm

end Lorenz.Library.Receive
