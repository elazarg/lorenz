import Lorenz.Plugin.Deployment
import Lorenz.Plugin.GateMeter

/-!
# Instruction visits in the linear-memory pass

Follow the actual cursor, memory access and branch decisions. A scan
enters its block and loop once. The back edge resumes at the exit test.
Delimiters, instance initialization and host work are free. Costs apply
to nontrapping executions and include the guest call instruction.
-/
namespace Lorenz.Plugin.Memory
open Wasm (Word Cost)

/-- A prepared pass has the same path cost with or without checks on each
initialized prefix and the largest scratch prefix written. -/
theorem prepared_meter {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (size : Within (sizes rs) e.limit e.caps)
    (loaded : Staged c.plan mem rs) :
    let s := initial rs args steps cells frames calls
    let m := start rs args steps cells frames calls mem
    let used := (e.provider.pass rs args).1.sink.high
    ∃ out, meter c.plan m = (some out,c.plan.body.spent rs s) ∧
      meter c.plan m (regions c.plan (sizes rs) used) = (some out,c.plan.body.spent rs s) ∧
      out.env c.plan.result = ((c.plan.body.meter rs s).1.getD s).env c.plan.result ∧
      out.env 4 = calls := by
  obtain ⟨r,out,src,charged,flag,quota,_⟩ := prepared_access c rs args steps cells frames calls mem
    len count arity size loaded
  dsimp only
  rw [Code.meter_eval,src]
  exact ⟨out,charged {} (default_covers ..),charged _ (regions_cover ..),flag,quota⟩

/-- Both host replies execute the two arguments, call, if, constant and
return. Work performed by the host is outside the guest instruction bill. -/
def terminal (flag calls : Word) : Cost :=
  if flag = 0 then appendCost wordTest ret
  else
    let both := appendCost wordTest wordTest
    if calls = 0 then appendCost both ret else appendCost both ⟨6,2,1⟩

def dispatch (p : Plan) (m : Machine) (host : List Word → Bool) (a : Access) :
    Option Outcome × Cost :=
  let gates := gateMeter p m.env
  match gates.1 with
  | none => (none,gates.2)
  | some false => (some ⟨0,none⟩,gates.2)
  | some true =>
    let pass := meter p m a
    let spent := appendCost gates.2 pass.2
    match pass.1 with
    | none => (none,spent)
    | some out =>
      (some (finish p out host),appendCost spent (terminal (out.env p.result) (out.env 4)))

/-- On success the second component is the cost of the actual path.
Only the first component is meaningful on a trap or decoding failure. -/
def invokeMeter (p : Plan) (bytes : ByteArray) (mem : Words) (lens : List Word)
    (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (access : Access := {}) : Option Outcome × Cost :=
  match read p bytes with
  | .ok () => dispatch p (fromWords mem lens steps cells frames calls args) host access
  | .error _ => (none,zero)

theorem invokeMeter_invoke (p : Plan) (bytes : ByteArray) (mem : Words)
    (lens : List Word) (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (a : Access := {}) :
    (invokeMeter p bytes mem lens steps cells frames calls args host a).1 =
      invoke p bytes mem lens steps cells frames calls args host a := by
  rw [invokeMeter,invoke]
  cases read p bytes with
  | error => rfl
  | ok u =>
    cases u
    let m := fromWords mem lens steps cells frames calls args
    change (dispatch p m host a).1 = (p.gates m.env).bind _
    simp only [dispatch,gateMeter_gates,meter_run]
    cases p.gates m.env with
    | none => rfl
    | some good =>
      cases good
      · rfl
      · cases run p m a <;> rfl

private theorem input_return (p : Plan) :
    appendCost (inputTest p) ret =
      totalCost zero zero zero (p.overhead + 6) p.inputStack := by
  have := p.inputStack_ge
  simp only [appendCost,inputTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem work_return (p : Plan) (a : Cost) :
    appendCost (appendCost (inputTest p) (priceTest a)) ret =
      totalCost a zero zero (p.overhead + 9) p.inputStack := by
  have := p.inputStack_ge
  simp only [appendCost,inputTest,priceTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem space_return (p : Plan) (a b : Cost) :
    appendCost (appendCost (appendCost (inputTest p) (priceTest a)) (priceTest b)) ret =
      totalCost a b zero (p.overhead + 12) p.inputStack := by
  have := p.inputStack_ge
  simp only [appendCost,inputTest,priceTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem frame_return (p : Plan) (a b : Cost) :
    let prices := appendCost (appendCost (inputTest p) (priceTest a)) (priceTest b)
    appendCost (appendCost prices wordTest) ret =
      totalCost a b zero (p.overhead + 15) p.inputStack := by
  have := p.inputStack_ge
  simp only [appendCost,inputTest,priceTest,wordTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem pass_return (p : Plan) (a b body : Cost) (flag calls : Word) :
    let prices := appendCost (appendCost (inputTest p) (priceTest a)) (priceTest b)
    appendCost (appendCost (appendCost prices wordTest) body) (terminal flag calls) =
      totalCost a b body (p.overhead + 13 + (if flag = 0 then 5 else if calls = 0 then 8 else 12))
        p.inputStack := by
  have := p.inputStack_ge
  unfold terminal
  split <;> (try split) <;>
    simp only [appendCost,inputTest,priceTest,wordTest,ret,totalCost] <;>
    congr 1 <;> omega

private def billed (g : Option Bool × Cost) (body : Cost) (flag calls : Word) : Cost :=
  if g.1 = some true then appendCost (appendCost g.2 body) (terminal flag calls) else g.2

private theorem append_zero (c : Cost) : appendCost c ⟨0,0,0⟩ = c := by
  simp [appendCost]

private theorem billed_tally (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (len : span (sizes rs) < 2^32)
    (count : rs.length = p.readers) (positive : 0 < p.readers)
    (ok : (gateMeter p (initial rs args steps cells frames calls).env).1 ≠ none) :
    let s := initial rs args steps cells frames calls
    let pass := p.body.meter rs s
    billed (gateMeter p s.env) pass.2 ((pass.1.getD s).env p.result) calls =
      p.tally rs args steps cells frames calls := by
  let s := initial rs args steps cells frames calls
  have accepted : p.accepts s.env ↔ Within (sizes rs) p.limit p.caps := by
    rw [Plan.accepts,Within,p.gateEnv_top s.env positive]
    simp only [s, initial_env]
    rw [p.lengths_arguments _ _ _ _ _ _ len (by simpa using count)]
  have w : s.env 1 = steps := by simp only [s,initial_env]; rfl
  have c : s.env 2 = cells := by simp only [s,initial_env]; rfl
  have f : s.env 3 = frames := by simp only [s,initial_env]; rfl
  dsimp only [s] at accepted w c f
  simp only [Plan.tally,gateMeter,Saves.run,Saves.spent,append_zero,accepted,w,c,f] at ok ⊢
  by_cases size : ¬ Within (sizes rs) p.limit p.caps
  · simp only [ite_eq_left size]
    exact input_return p
  simp only [ite_eq_right size] at ok ⊢
  cases h : p.steps.eval (p.gateEnv (initial rs args steps cells frames calls).env) with
  | none => rw [h] at ok; contradiction
  | some a =>
    simp only [h,Option.getD_some] at ok ⊢
    by_cases work : steps < a
    · simp only [ite_eq_left work]
      exact work_return p _
    simp only [ite_eq_right work] at ok ⊢
    cases k : p.cells.eval (p.gateEnv (initial rs args steps cells frames calls).env) with
    | none => rw [k] at ok; contradiction
    | some b =>
      simp only [k,Option.getD_some] at ok ⊢
      by_cases space : cells < b
      · simp only [ite_eq_left space]
        exact space_return p _ _
      simp only [ite_eq_right space]
      by_cases depth : frames = 0
      · simp only [ite_eq_left depth]
        exact frame_return p _ _
      · simp only [ite_eq_right depth]
        exact pass_return p _ _ _ _ _

private theorem dispatch_billed (p : Plan) (m : Machine) (host : List Word → Bool) (a : Access)
    (body : Cost) (flag calls : Word) {permit : Bool}
    (gate : (gateMeter p m.env).1 = some permit)
    (ok : permit = true → ∃ out, meter p m a = (some out,body) ∧
      out.env p.result = flag ∧ out.env 4 = calls) :
    (dispatch p m host a).2 = billed (gateMeter p m.env) body flag calls := by
  cases permit with
  | false =>
    simp only [dispatch,billed,gate]
    rfl
  | true =>
    obtain ⟨out,pass,result,quota⟩ := ok rfl
    simp only [dispatch,billed,gate,pass,result,quota,ite_true]

section
variable {e : Entry} (c : Prepared e)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Staged c.plan mem rs)
include len count arity loaded

/-- Even if all memory accesses would trap, a denial executes and pays
only the preamble and the gates reached by that invocation. -/
theorem dispatch_tally (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    (dispatch c.plan (start rs args steps cells frames calls mem) host a).2 = c.plan.tally rs args steps cells frames calls := by
  let s := initial rs args steps cells frames calls
  let m := start rs args steps cells frames calls mem
  let permit := e.admitted (sizes rs) (allowance steps cells frames)
  have gate : (gateMeter c.plan m.env).1 = some permit :=
    (gateMeter_gates c.plan s.env).trans (c.gates rs args steps cells frames calls len count)
  have price := billed_tally c.plan rs args steps cells frames calls len
    (count.trans c.readers.symm) (c.readers.symm ▸ e.positive)
    (fun bad => Option.some_ne_none _ (gate.symm.trans bad))
  refine (dispatch_billed c.plan m host a _ _ _ gate ?_).trans price
  intro yes
  obtain ⟨r,out,src,charged,flag,quota,_⟩ := prepared_access c rs args steps cells frames
    calls mem len count arity ((e.admitted_iff _ _).mp yes).1 (loaded yes)
  refine ⟨out,charged a (cover yes),?_,quota⟩
  rw [Code.meter_eval,src]
  exact flag

end

variable {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Staged c.plan mem rs)
include len count arity loaded

theorem invokeMeter_tally_for (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    (invokeMeter c.plan bytes mem ((sizes rs).map (BitVec.ofNat 32)) steps cells frames calls
      args host a).2 = c.plan.tally rs args steps cells frames calls := by
  rw [invokeMeter,c.decoded,fromWords_start]
  exact dispatch_tally c.toPrepared rs args steps cells frames calls mem host len count arity loaded a cover

/-- Specialize a certified deployment to the lengths of this invocation.
The cost at these lengths covers every path including early denial and
stays within the module's unrestricted bill. -/
theorem invokeMeter_boundAt (a : Access)
    (cover : e.admitted (sizes rs) (allowance steps cells frames) = true →
      a.Covers c.plan (sizes rs) (e.provider.pass rs args).1.sink.high) :
    let bound := c.plan.boundAt (sizes rs)
    (invokeMeter c.plan bytes mem ((sizes rs).map (BitVec.ofNat 32)) steps cells frames calls
      args host a).2.Le bound ∧ bound.Le c.bill.toCost := by
  rw [invokeMeter_tally_for c rs args steps cells frames calls mem host len count arity loaded a cover]
  exact ⟨c.plan.tally_le_boundAt rs args steps cells frames calls, c.plan.boundAt_le _⟩

/-- Physical costs agree with the logical bill on both ordinary memory
and a watch that traps on reads from padding or out-of-range stores. -/
theorem invokeMeter_tally :
    let used := (e.provider.pass rs args).1.sink.high
    let observed := fun a => invokeMeter c.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host a
    (observed {}).2 = c.plan.tally rs args steps cells frames calls ∧
    (observed (regions c.plan (sizes rs) used)).2 = c.plan.tally rs args steps cells frames calls := by
  have paid := invokeMeter_tally_for c rs args steps cells frames calls mem host len count arity loaded
  exact ⟨paid {} (fun _ => default_covers ..),paid _ (fun _ => regions_cover ..)⟩

end Lorenz.Plugin.Memory

namespace Lorenz.Plugin.Certificate
open Wasm (Word)

/-- The checked guest returns the source outcome and incurs the same
instruction, value stack and control label costs under both access policies.
The public bill bounds all three measurements. -/
theorem deployed_meter {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted (sizes rs) (allowance steps cells frames) = true → Memory.Staged c.plan mem rs) :
    let used := (e.provider.pass rs args).1.sink.high
    let cost := c.plan.tally rs args steps cells frames calls
    let expected := (some (e.run rs args (allowance steps cells frames) calls.toNat host),cost)
    let measured := fun a =>
      Memory.invokeMeter c.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
        steps cells frames calls args host a
    measured {} = expected ∧ measured (Memory.regions c.plan (sizes rs) used) = expected ∧
      cost.Le c.bill.toCost := by
  obtain ⟨plain,checked⟩ := c.deployed rs args steps cells frames calls mem host len count arity loaded
  obtain ⟨raw,watched⟩ :=
    Memory.invokeMeter_tally c rs args steps cells frames calls mem host len count arity loaded
  have bound := (c.checked rs args steps cells frames calls host len count arity).2
  refine ⟨Prod.ext ?_ raw,Prod.ext ?_ watched,bound⟩
  · exact (Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ _).trans plain
  · exact (Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ _).trans checked

end Lorenz.Plugin.Certificate
