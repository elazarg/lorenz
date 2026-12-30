import Proofs.BookingBytes
import Lorenz.Plugin.Observable

/-!
# Fused and separate warehouse validation

One provider emits while validating, the other validates the whole
reader first. A bad later bin can leave a different private prefix.
The client sees neither prefix on a rejection. Accepted lists agree
exactly, in order, and the client has identical admission gates.
-/
namespace Lorenz.Library.Booking
open Lorenz.Stream Lorenz.Stream.Fold Plugin Scalar

/-- No assumption on length, contents, argument range or record alignment. -/
theorem offers (rs : Readers) (args : List Word) :
    fused.offer rs args = separate.offer rs args :=
  ((Observable.allOffers? fused separate).get (by decide +kernel)).down.2.2 rs args

/-- Every budget, credit grant and accepting or refusing host. -/
theorem settlement (rs : Readers) (args : List Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) :
    fused.run rs args b calls host = separate.run rs args b calls host :=
  (Entry.agree_iff fused separate rs args b).mpr
    ⟨Entry.same_gates gates.1 gates.2 _ _, fun _ => offers rs args⟩ calls host

/-- A late rejection is a genuine counterexample to equality of raw
stream returns. The first bin requested nine units before the second
bin's invalid identifier forced rejection. -/
theorem rejected_prefix :
    fused.provider.run [[7,1,0,0,1,0],[]] [10] = ([7,9],0) ∧
    separate.provider.run [[7,1,0,0,1,0],[]] [10] = ([],0) := by
  simp only [Func.run,Func.pass,Func.start,
    fused_eq.1,fused_eq.2.1,fused_eq.2.2,separate_eq.1,separate_eq.2.1,separate_eq.2.2,
    ← Prod.mk.injEq]
  kernel_rfl

def Loaded (bins holds : List Word) (mem : Memory.Words) :=
  Memory.Contains mem 0 bins ∧ Memory.Contains mem 9600 holds

variable {src : Named.Source} {bytes : ByteArray} {cap : Wasm.Bill}

def Delivers (r : Replay src bytes cap) (bins holds : List Word)
    (level steps cells frames calls : Word) (mem : Memory.Words) (host : List Word → Bool)
    (expected : Outcome) : Prop :=
  let lens := [BitVec.ofNat 32 bins.length,BitVec.ofNat 32 holds.length]
  let bill := r.bill [bins,holds] [level] steps cells frames calls
  r.invoke mem lens steps cells frames calls [level] host = some expected ∧
    Memory.invokeMeter r.plan bytes mem lens steps cells frames calls [level] host =
      (some expected,bill.toCost) ∧ bill.Fits cap

private theorem deploy (r : Replay src bytes cap) (e : Entry) (link : r.entry = e)
    (bins holds : List Word)
    (level steps cells frames calls : Word) (mem : Memory.Words) (host : List Word → Bool)
    (count : e.provider.readers = ["bins","holds"])
    (arity : e.provider.params = ["level"]) (caps : e.caps = [9600,128])
    (binlen : bins.length < 2^32) (holdlen : holds.length < 2^32)
    (ready : e.admitted [bins.length,holds.length] (allowance steps cells frames) →
      Loaded bins holds mem) :
    Delivers r bins holds level steps cells frames calls mem host
      (e.run [bins,holds] [level] (allowance steps cells frames) calls.toNat host) := by
  subst e
  have pair : r.entry.provider.readers.length = 2 := by rw [count]; rfl
  have scalar : [level].length = r.entry.provider.params.length := by rw [arity]; rfl
  have len : span (sizes [bins,holds]) < 2^32 := by simp [span,sizes]; omega
  have staged : r.entry.admitted (sizes [bins,holds]) (allowance steps cells frames) →
      Memory.Staged r.plan mem [bins,holds] := by
    intro gate i inside
    rw [r.certificate.readers,pair] at inside
    obtain ⟨left,right⟩ := ready gate
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa [Plan.base,r.certificate.dense,r.certificate.caps,caps,Caps.base,Stream.readAt]
        using left
    · simpa [Plan.base,r.certificate.dense,r.certificate.caps,caps,Caps.base,Stream.readAt]
        using right
  have plain := r.run [bins,holds] [level] steps cells frames calls mem host
    len pair.symm scalar staged
  have watched := r.metered [bins,holds] [level] steps cells frames calls mem host
    len pair.symm scalar staged
  exact ⟨plain.1,watched.1,watched.2.2.2⟩

/-- A common result for the two deployed images. A denial requires no
initialization, and even a funded request can use different scratch data. -/
theorem delivery (bins holds : List Word) (level steps cells frames calls : Word)
    (old new : Memory.Words) (host : List Word → Bool)
    (binlen : bins.length < 2^32) (holdlen : holds.length < 2^32)
    (ready : fused.admitted [bins.length,holds.length] (allowance steps cells frames) →
      Loaded bins holds old ∧ Loaded bins holds new) :
    let answer := fused.run [bins,holds] [level] (allowance steps cells frames) calls.toNat host
    Delivers first bins holds level steps cells frames calls old host answer ∧
    Delivers second bins holds level steps cells frames calls new host answer := by
  constructor
  · exact deploy first fused (by kernel_rfl) bins holds level steps cells frames calls old host
      fused_eq.1 fused_eq.2.1 layouts.1 binlen holdlen (fun gate => (ready gate).1)
  · rw [settlement]
    exact deploy second separate (by kernel_rfl) bins holds level steps cells frames calls new host
      separate_eq.1 separate_eq.2.1 layouts.2 binlen holdlen
      (fun gate => (ready ((Entry.same_gates gates.1 gates.2 _ _).trans gate)).2)

end Lorenz.Library.Booking
