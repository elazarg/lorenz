import Lorenz.Plugin.Pipeline.Correct
import Lorenz.Plugin.Pipeline.Search
import Lorenz.Plugin.Pipeline.Bound

/-!
# From source budgets to request and deployment bounds

After the wrapper passes its gates, every read of the intermediate is
within the producer's retained prefix. Its promised maximum is enough to
bound all consumer paths, even when the consumer rescans that prefix.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm (Word)
open Lorenz.Stream (Readers)

namespace Certificate

/-- Keep the deployment bill abstract when the concrete certificate
contains a large source graph and a complete module. -/
theorem boundAt_le_bill {c bytes} (a : Certificate c bytes) (ns : List Nat)
    (priced : List Word := []) : (a.boundAt ns priced).Le a.bill.toCost :=
  a.boundAt_le ns priced

variable {c : Pipeline} {bytes : ByteArray} (a : Certificate c bytes)
  (rs : Readers) (args : List Word) (steps cells frames calls : Word)
  (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
  (arity : args.length = c.params)

include len count arity

/-- The same submitted bytes, one ordinary memory and one with
per-function access watches, agree on the result and the charge. -/
theorem deployed (mem : Memory.Words) (host : List Word → Bool)
    (loaded : c.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs) :
    let fee := a.image.tally rs args steps cells frames calls
    let expected := (some (c.run rs args (allowance steps cells frames) calls.toNat host),fee)
    let go := fun mask => invokeMeter a.image bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host mask
    go [] = expected ∧ go (c.watch a.image rs args) = expected ∧
      fee.Le (a.boundAt (sizes rs)) ∧ (a.boundAt (sizes rs)).Le a.bill.toCost := by
  have run := a.dispatch rs args steps cells frames calls mem host
  simp only [invokeMeter,a.decoded,Memory.fromWords_start]
  exact ⟨run [] len count arity loaded (fun _ => unrestricted _),
    run _ len count arity loaded (fun _ => restricted _),
    a.tally_le rs args steps cells frames calls len count arity [] (Or.inl rfl),a.boundAt_le_bill _⟩

end Certificate

/-- A length-specific cap survives the selection of implementations
throughout the pipeline. -/
theorem Selection.covers {c req ns k priced} (a : Selection c req ns (some k) priced)
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (shape : sizes rs = ns) (agree : priced = [] ∨ priced = args) :
    (a.checked.image.tally rs args steps cells frames calls).ops ≤ k := by
  subst ns
  exact Nat.le_trans (a.checked.tally_le rs args steps cells frames calls len count arity priced agree).1 a.request

end Lorenz.Plugin.Pipeline
