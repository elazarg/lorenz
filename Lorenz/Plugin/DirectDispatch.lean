import Lorenz.Plugin.DirectFinish
import Lorenz.Plugin.Prefix
import Lorenz.Wasm.DirectInvoke
import Lorenz.Plugin.DirectBody

/-!
# Compose the gate, statement and settlement instruction proofs

The metered dispatcher supplies an intermediate result. A body proof
is required only on admission. In that case the prepared pass invariant
also proves that the entire publication slice lies in the guest's page
range, including an empty output at the end of memory.
-/
namespace Lorenz.Plugin.DirectPlan
open Wasm Wasm.Direct

private theorem staged_pass {e : Entry} (c : Prepared e)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (size : Within (sizes rs) e.limit e.caps)
    (loaded : Memory.Staged c.plan mem rs) :
    let m := Memory.start rs args steps cells frames calls mem
    ∃ out fee, Memory.meter c.plan m = (some out,fee) ∧
      Fits c.plan.pages (BitVec.ofNat 32 (4 * c.plan.scratch)) (out.env c.plan.slots) := by
  obtain ⟨r,src,_,_,buffer,_⟩ := c.pass rs args steps cells frames calls count arity size
  obtain ⟨out,_,ok,_⟩ := Memory.prepared_sound c rs args steps cells frames calls mem
    len count arity size loaded src buffer
  refine ⟨out,_,ok.measured,?_⟩
  have bound : r.sink.high ≤ Caps.maxWidth e.provider e.caps e.limit := by
    rw [buffer]
    exact Nat.le_trans (e.pass_priced rs args).2 (Caps.width_le e.provider size)
  have addr : 4 * c.plan.scratch < 2^32 := by have := c.address; omega
  rw [Fits,ok.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addr]
  have := c.memory.2.2
  have := r.sink.bounded
  omega

private theorem dispatch {e : Entry} (c : Prepared e) (good : DirectBody.supported c.plan.body = true)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Memory.Staged c.plan mem rs)
    {out : Outcome} {fee : Cost}
    (measured : Memory.dispatch c.plan (Memory.start rs args steps cells frames calls mem) host {} =
      (some out,fee)) :
    Runs c.plan.pages host (expected c.plan).code
      ⟨(Memory.start rs args steps cells frames calls mem).env,mem,none⟩ []
      (DirectFinish.returned out) fee := by
  let m := Memory.start rs args steps cells frames calls mem
  let allowed := e.admitted (sizes rs) (allowance steps cells frames)
  have valid : (Memory.gateMeter c.plan m.env).1 = some allowed :=
    (Memory.gateMeter_gates c.plan m.env).trans (c.gates rs args steps cells frames calls len count)
  have first := GateCode.code_run (GateCode.sized c) (by rw [c.arity]; omega) _ {} _ valid
  change Memory.dispatch c.plan m host {} = _ at measured
  by_cases yes : allowed = true
  · obtain ⟨last,bill,spent,fits⟩ := staged_pass c rs args steps cells frames calls mem
      len count arity ((e.admitted_iff _ _).mp yes).1 (loaded yes)
    change Memory.meter c.plan m = _ at spent
    rw [ite_eq_left yes] at first
    rw [yes] at valid
    simp only [Memory.dispatch,valid,spent,Prod.mk.injEq,Option.some.injEq] at measured
    obtain ⟨rfl,rfl⟩ := measured
    have pass := DirectBody.body_run host good rfl spent
    exact ((lift_run c.plan.pages host first mem).seq pass).seq
      (DirectFinish.code_run c.plan last host fits)
  · rw [ite_eq_right yes] at first
    rw [Bool.eq_false_iff.mpr yes] at valid
    simp only [Memory.dispatch,valid,Prod.mk.injEq,Option.some.injEq] at measured
    obtain ⟨rfl,rfl⟩ := measured
    exact ((lift_run c.plan.pages host first mem).stops _).stops _

/-- Start from the literal module with just ABI parameters, the memory
and a host function. Any recursion fuel at least the measured number of
instructions suffices, including the per-request or deployment ceiling. -/
theorem execute {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (good : DirectBody.supported c.plan.body = true)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : Host)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Memory.Staged c.plan mem rs) :
    let fee := c.plan.tally rs args steps cells frames calls
    let result := e.run rs args (allowance steps cells frames) calls.toNat host
    let params := arguments (sizes rs) args steps cells frames calls
    (∀ fuel, fee.ops ≤ fuel → Direct.invoke fuel bytes c.plan.exportName params mem host =
      some (DirectFinish.returned result,fee)) ∧
    fee.Le (c.plan.boundAt (sizes rs)) ∧ fee.Le c.deployment.toCost := by
  refine ⟨?_,c.plan.tally_le_boundAt ..,c.tally_le_deployment rs args steps cells frames calls count⟩
  intro fuel enough
  have n : (arguments (sizes rs) args steps cells frames calls).length = c.plan.arity := by
    have := e.positive
    simp only [arguments,List.length_append,List.length_tail,List.length_map,
      List.length_cons,List.length_nil,arity,sizes_length,count,c.arity]
    omega
  obtain ⟨measured,_⟩ := c.deployed_meter rs args steps cells frames calls mem host len count arity loaded
  simp only [Memory.invokeMeter,c.decoded,Memory.fromWords_start] at measured
  have same := readPorts_direct c.parsedPorts good
  have runs := dispatch c.toPrepared good rs args steps cells frames calls mem host
    len count arity loaded measured
  rw [Memory.start,initial_env] at runs
  exact of_runs same.2 n runs enough

end Lorenz.Plugin.DirectPlan
