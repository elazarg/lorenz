import Lorenz.Plugin.Chain.Correct
import Lorenz.Plugin.Chain.Search

/-!
# From source budgets to request and deployment bounds

After the wrapper passes its gates, every read of the intermediate is
within the producer's retained prefix. Its promised maximum is enough to
bound all consumer paths, even when the consumer rescans that prefix.
-/
namespace Lorenz.Plugin.Chain
open Wasm (Word)
open Lorenz.Stream (Readers)

private theorem spent_cons (p : Code) (s : State) (xs : List Word) (rs : Readers)
    {limit n : Nat} (size : xs.length ≤ n) (fit : span (n :: sizes rs) ≤ limit) :
    (p.spent (xs :: rs) s).Le (p.ceilingAt limit (n :: sizes rs)) := by
  have actual : span (sizes (xs :: rs)) ≤ limit := by
    simp only [span,sizes,List.map_cons,List.foldr_cons,Nat.max_le] at *
    exact ⟨Nat.le_trans size fit.1,fit.2⟩
  apply p.spent_le_ceilingAt_of_le _ _ actual
  intro i
  cases i with
  | zero => exact size
  | succ i =>
    simp only [Stream.readAt, sizes, List.getElem?_cons_succ, List.getElem?_map]
    cases rs[i]? <;> exact Nat.le_refl _

namespace Certificate
variable {c : Chain} {bytes : ByteArray} (a : Certificate c bytes)
  (rs : Readers) (args : List Word) (steps cells frames calls : Word)
  (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
  (arity : args.length = c.params)

include len count arity

theorem tally_le :
    (a.image.tally rs args steps cells frames calls).Le (a.boundAt (sizes rs)) := by
  let w := (initial rs args steps cells frames calls).env
  let g := Memory.gateMeter a.image.gate w
  simp only [Image.tally,a.routing.firstReaders,a.routing.prefixArgs_eq]
  split
  · rename_i h
    have hg : Memory.gateMeter a.image.gate w = (some true,g.2) := Prod.ext h rfl
    rw [a.gateMeter rs args steps cells frames calls len count,Option.some.injEq] at h
    have valid := ((c.admitted_iff _ _).mp h).1
    let left := rs.take c.cut
    let xs := args.take c.splitAt
    let start := initial left xs steps cells frames calls
    have time : (a.image.first.body.spent left start).Le
        (a.image.first.body.ceilingAt c.limit ((sizes rs).take c.cut)) := by
      have sizesLeft : sizes left = (sizes rs).take c.cut := List.map_take
      rw [← sizesLeft]
      exact Code.spent_le_ceilingAt _ _ _ (by rw [sizesLeft]; exact c.prefix_le valid)
    split
    · exact a.image.invalidFee_le w hg time
    obtain ⟨r,ran,out,_,_,_⟩ := a.first.pass left xs steps cells frames calls
      (List.length_take_of_le (count.symm ▸ Nat.le_add_right ..))
      (List.length_take_of_le (arity.symm ▸ Nat.le_add_right ..))
    have result : a.image.first.body.eval left start = some r := ran
    dsimp only [start,left,xs] at result out
    simp only [Code.meter_eval,result,Option.getD_some,out]
    apply a.image.finishFee_le w hg time
    have hi := (c.first.pass_priced left xs).2
    have fit := c.suffix_le valid (c.middle_le valid)
    rw [show sizes left = (sizes rs).take c.cut from List.map_take] at hi
    rw [show (sizes rs).drop c.cut = sizes (rs.drop c.cut) from List.map_drop.symm] at fit
    rw [show (sizes rs).drop c.cut = sizes (rs.drop c.cut) from List.map_drop.symm]
    apply spent_cons _ _ _ _ _ fit
    dsimp only [Stream.Func.run, Stream.Frame.output]
    rw [List.length_reverse, Stream.Sink.length_eq]
    exact Nat.le_trans (Stream.Sink.bounded _) hi
  · exact a.image.gate_le w _ _

/-- The same submitted bytes, one ordinary memory and one with
per-function access watches, agree on the result and the charge. -/
theorem deployed (mem : Memory.Words) (host : List Word → Bool)
    (loaded : c.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged a.image.gate mem rs) :
    let fee := a.image.tally rs args steps cells frames calls
    let expected := (some (c.run rs args (allowance steps cells frames) calls.toNat host),fee)
    let go := fun mask => invokeMeter a.image bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host mask
    go {} = expected ∧ go (c.watch a.image rs args) = expected ∧
      fee.Le (a.boundAt (sizes rs)) ∧ (a.boundAt (sizes rs)).Le a.bill.toCost := by
  have run := a.dispatch rs args steps cells frames calls mem host
  simp only [invokeMeter,a.decoded,Memory.fromWords_start]
  exact ⟨run {} len count arity loaded (fun _ =>
      ⟨Memory.default_covers ..,fun _ => Memory.default_covers ..⟩),
    run _ len count arity loaded (fun _ =>
      ⟨Memory.regions_cover ..,fun _ => Memory.regions_cover ..⟩),
    a.tally_le rs args steps cells frames calls len count arity,a.boundAt_le _⟩

end Certificate

/-- A length-specific cap survives the selection of either implementation
at either stage. -/
theorem Selection.covers {c req ns k} (a : Selection c req ns (some k))
    (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (shape : sizes rs = ns) : (a.checked.image.tally rs args steps cells frames calls).ops ≤ k := by
  subst ns
  exact Nat.le_trans (a.checked.tally_le rs args steps cells frames calls len count arity).1 a.request

end Lorenz.Plugin.Chain
