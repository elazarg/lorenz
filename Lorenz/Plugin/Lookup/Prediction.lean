import Lorenz.Plugin.Lookup.Subsnapshot
import Lorenz.Plugin.Lookup.Deployed

/-!
# Predicting the receipt of a certified lookup

An observation can be made at the full table even when actual calls
may be missing or interrupted. Each module has its own bill and
execution path. Agreement is on receipts in the checked plan model.
-/
namespace Lorenz.Plugin.Lookup
open Scalar

/-- Predict both the ordinary and access-checked invocations of this
binary. Only an admitted request requires initialized input memory. -/
theorem predict_deployed {s : Spec} {ports : Ports} {c : Pipeline} {bytes : ByteArray}
    (a : Pipeline.Certificate c bytes ports (some s)) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (len : span (sizes rs) < 2^32)
    (count : rs.length = c.readers) (arity : args.length = c.params)
    (mem : Memory.Words) {small large : Host} (hs : Subsnapshot small large)
    (host : Delivery.Host)
    (loaded : c.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs) :
    let receipt := (predict (observation s ports c rs args large)
      (allowance steps cells frames) calls.toNat host).restrict small
    let go := fun mask => invoke s ports a.image bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args small host mask
    (go []).1 = some receipt ∧ (go (watch s small calls c a.image rs args)).1 = some receipt := by
  have h := deployed a rs args steps cells frames calls len count arity mem small host loaded
    args (.inr rfl)
  dsimp only
  rw [predict_subsnapshot _ _ _ _ _ _ _ _ hs]
  exact ⟨congrArg Prod.fst h.1,congrArg Prod.fst h.2.1⟩

end Lorenz.Plugin.Lookup
