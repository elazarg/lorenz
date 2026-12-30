import Lorenz.Plugin.Delivery.Meter
import Lorenz.Plugin.Pipeline.Correct
import Lorenz.Plugin.Pipeline.Search
import Lorenz.Plugin.Pipeline.Bound

/-!
# Named publication from a checked pipeline

Only the last helper can offer a payload. The same validated route and
access watches cover every reply. The guest charge includes the terminal
instructions even if a callback interrupts execution.
-/
namespace Lorenz.Plugin.Delivery
open Wasm (Word Cost)
open Lorenz.Stream (Readers)

/-- Check the imports, shifted call indices and complete settlement code
before replaying the wrapper on raw memory and ABI arguments. -/
def invokePipeline (ports : Ports) (m : Pipeline.Image) (bytes : ByteArray)
    (mem : Memory.Words) (lens : List Word) (steps cells frames calls : Word)
    (args : List Word) (host : Host) (mask : Pipeline.Watch := []) : Option Receipt × Cost :=
  match Pipeline.readPorts ports m bytes with
  | .ok () =>
    let start := Memory.fromWords mem lens steps cells frames calls args
    continueMeter ports calls host (m.dispatch start (primary ports host) mask)
  | .error _ => (none,Memory.zero)

variable {c : Pipeline} {bytes : ByteArray} {ports : Ports}

/-- A request can use the length-only ceiling or the ceiling specialized
to the supplied scalar arguments. Both include all fallback imports. -/
theorem pipeline_deployed (a : Pipeline.Certificate c bytes ports)
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
    (arity : args.length = c.params) (mem : Memory.Words) (host : Host)
    (loaded : c.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    let pub := c.publication rs args (allowance steps cells frames)
    let receipt := finish ports pub calls.toNat host
    let cost := a.image.tally rs args steps cells frames calls
    let fee := {cost with ops := cost.ops + receipt.extraOps}
    let cap := ports.meter (a.boundAt (sizes rs) priced)
    let go := fun mask => invokePipeline ports a.image bytes mem
      ((sizes rs).map (BitVec.ofNat 32)) steps cells frames calls args host mask
    go [] = (some receipt,fee) ∧ go (c.watch a.image rs args) = (some receipt,fee) ∧
      fee.Le cap ∧ cap.Le a.bill.toCost := by
  have run := a.dispatch rs args steps cells frames calls mem (primary ports host)
  simp only [invokePipeline,a.parsedPorts,Memory.fromWords_start]
  refine ⟨?_,?_,cost_le ports _ calls host
    (a.tally_le rs args steps cells frames calls len count arity priced agree),
    ports.meter_mono (a.boundAt_le _ _)⟩
  · rw [run [] len count arity loaded (fun _ => Pipeline.unrestricted _)]
    exact continueMeter_ok ..
  · rw [run (c.watch a.image rs args) len count arity loaded (fun _ => Pipeline.restricted _)]
    exact continueMeter_ok ..

/-- A caller-supplied operation limit covers the selected implementation
and all retries on the same payload. -/
theorem pipeline_covers {req ns k priced}
    (a : Pipeline.Selection c req ns (some k) priced ports)
    (rs : Readers) (args : List Word) (steps cells frames calls : Word) (host : Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
    (arity : args.length = c.params) (shape : sizes rs = ns)
    (agree : priced = [] ∨ priced = args) :
    let pub := c.publication rs args (allowance steps cells frames)
    let cost := a.checked.image.tally rs args steps cells frames calls
    cost.ops + (finish ports pub calls.toNat host).extraOps ≤ k := by
  subst ns
  exact Nat.le_trans (cost_le ports _ calls host
    (a.checked.tally_le rs args steps cells frames calls len count arity priced agree)).1 a.request

/-- A synchronous Boolean reply from each import on the offered payload
guarantees a numeric status. The deployment bound also covers interruption. -/
theorem pipeline_return (ports : Ports) (c : Pipeline) (rs : Readers)
    (args : List Word) (b : Budget) (calls : Nat) (host : Host)
    (abi : ∀ p ∈ ports.names, ∀ xs, c.publication rs args b = .offer xs → host p xs ≠ .abort) :
    ∃ status, (finish ports (c.publication rs args b) calls host).status = some status := by
  cases pub : c.publication rs args b with
  | denied => exact ⟨0,rfl⟩
  | invalid => exact ⟨1,rfl⟩
  | offer xs =>
    apply Option.ne_none_iff_exists'.mp
    intro stop
    have last := (abort_iff _ _ _ _).mp stop
    obtain ⟨a,ha,reply⟩ := Option.map_eq_some_iff.mp last
    obtain ⟨_,eq⟩ := List.getLast?_eq_some_iff.mp ha
    have seen : a ∈ (finish ports (.offer xs) calls host).attempts := by simp [eq]
    have member : a.port ∈ ports.names :=
      (ordered ports (.offer xs) calls host).subset (List.mem_map.mpr ⟨a,seen,rfl⟩)
    exact abi _ member xs pub ((replies ports calls host xs a seen).trans reply)

end Lorenz.Plugin.Delivery
