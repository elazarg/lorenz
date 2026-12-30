import Lorenz.Owner.Emit
import Lorenz.Plugin.MemoryMeter

/-!
# Running a compiled owner script without copying the input

The host keeps the input prefix and supplies its length. Use the words
already in guest memory as a witness for the general deployment theorem.
Changing those words preserves the reply and the scratch high-water mark.
-/
namespace Lorenz.Owner.Script
open Scalar Plugin

/-- Both ordinary and watched execution give the source outcome for
any initial memory, including when the length gate denies the call. -/
theorem deployed (p : Script) (params : List String) (maxInput : Nat) {bytes : ByteArray}
    (c : Certificate (p.entry params maxInput) bytes) (xs args : List Word)
    (steps cells frames calls : Word) (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32) (arity : args.length = params.length) :
    let e := p.entry params maxInput
    let used := (e.provider.pass [xs] args).1.sink.high
    let expected := some (e.run [xs] args (allowance steps cells frames) calls.toNat host)
    let go := fun a => Memory.invokeMeter c.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls args host a
    ∃ cost : Wasm.Cost, go {} = (expected,cost) ∧
      go (Memory.regions c.plan [xs.length] used) = (expected,cost) ∧
      cost.Le (c.plan.boundAt [xs.length]) ∧ cost.Le c.deployment.toCost := by
  let ys := Memory.slice mem (c.plan.base 0) xs.length
  have length : ys.length = xs.length := by simp [ys, Memory.slice]
  have shape : sizes [ys] = [xs.length] := by simp [sizes, length]
  have loaded : Memory.Staged c.plan mem [ys] := by
    intro r hr
    rw [c.readers] at hr
    have zero : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    subst r
    intro i v hit
    change ys[i]? = some v at hit
    obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp hit
    simpa [ys, Memory.slice] using value
  have start : Stream.Frame.start ["input"] params [ys] args =
      Stream.Frame.start ["input"] params [xs] args := by
    simp [Stream.Frame.start, length]
  let e := p.entry params maxInput
  have same : e.run [ys] args (allowance steps cells frames) calls.toNat host =
      e.run [xs] args (allowance steps cells frames) calls.toNat host := by
    simp only [e, Entry.run_publication, Entry.publication, offer, start, shape,
      show sizes [xs] = [xs.length] from rfl]
  have high : (e.provider.pass [ys] args).1.sink.high =
      (e.provider.pass [xs] args).1.sink.high := by
    simp only [e, peak, start]
  obtain ⟨plain, watch, _⟩ := c.deployed_meter [ys] args steps cells frames calls mem host
    (by simpa [shape, span] using len) rfl arity (fun _ => loaded)
  have bounded := c.plan.tally_le_boundAt [ys] args steps cells frames calls
  rw [shape] at bounded
  rw [shape, same] at plain
  rw [shape, same, high] at watch
  exact ⟨_, plain, watch, bounded, bounded.trans (c.boundAt_le_deployment _ rfl)⟩

end Lorenz.Owner.Script
