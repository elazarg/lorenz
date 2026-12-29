import Lorenz.Plugin.Deployment

/-!
# Instruction visits in the linear-memory pass

Follow the actual cursor, memory access and branch decisions. A scan
enters its block and loop once. The back edge resumes at the exit test.
Delimiters, instance initialization and host work are free. Costs apply
to nontrapping executions and include the guest call instruction.
-/
namespace Lorenz.Plugin.Memory
open Wasm (Word Env Cost)

/-- A prepared pass has the same path cost with or without strict
access checks. Check every word written, including any discarded by
a checkpoint. The final control words are those used by Plan.tally. -/
theorem prepared_meter {e : Entry} (c : Prepared e) (xs args : List Word)
    (steps cells frames calls : Word) (mem : Words)
    (arity : args.length = e.provider.params.length) (size : xs.length ≤ e.limit)
    (loaded : Contains mem 0 xs) :
    let s := initial xs args steps cells frames calls
    let m := start xs args steps cells frames calls mem
    let used := (e.provider.pass [xs] args).1.sink.high
    ∃ out, meter c.plan m = (some out,c.plan.body.spent xs s) ∧
      meter c.plan m (regions c.plan xs.length used) = (some out,c.plan.body.spent xs s) ∧
      out.env c.plan.result = ((c.plan.body.meter xs s).1.getD s).env c.plan.result ∧
      out.env 4 = calls := by
  obtain ⟨r,src,_,_,buffer,width⟩ := c.pass xs args steps cells frames calls arity
  obtain ⟨t,_,ok,flag,quota,_⟩ := prepared_sound c xs args steps cells frames calls mem
    arity size loaded src width
  have len : ((start xs args steps cells frames calls mem).env 0).toNat = xs.length := by
    simp only [start,initial_env]
    change (BitVec.ofNat 32 xs.length).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := c.address; omega)]
  have guarded := ok.watched
  rw [len] at guarded
  dsimp only
  rw [← buffer,Code.meter_eval,src]
  exact ⟨t,ok.measured,guarded,flag,quota⟩

/- The input test uses two operands, an unsigned comparison and an if.
Each price test keeps one operand below the scalar expression. Each
failed test adds the constant and return of its selected exit. -/
private def inputTest : Cost := ⟨4,2,1⟩
private def wordTest : Cost := ⟨3,1,1⟩
private def ret : Cost := ⟨2,1,1⟩
private def priceTest (e : Cost) : Cost := ⟨3+e.ops,e.stack+1,max 1 e.control⟩

def gateMeter (p : Plan) (w : Env) : Option Bool × Cost :=
  if p.limit < (w 0).toNat then (some false,appendCost inputTest ret)
  else
    let work := appendCost inputTest (priceTest (p.steps.spent w))
    match p.steps.eval w with
    | none => (none,work)
    | some a =>
      if w 1 < a then (some false,appendCost work ret)
      else
        let space := appendCost work (priceTest (p.cells.spent w))
        match p.cells.eval w with
        | none => (none,space)
        | some b =>
          if w 2 < b then (some false,appendCost space ret)
          else
            let depth := appendCost space wordTest
            if w 3 = 0 then (some false,appendCost depth ret)
            else (some true,depth)

theorem gateMeter_gates (p : Plan) (w : Env) : (gateMeter p w).1 = p.gates w := by
  simp only [gateMeter,Plan.gates,BitVec.lt_def,bind]
  split
  · rfl
  cases p.steps.eval w with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    split
    · rfl
    cases p.cells.eval w with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      split
      · rfl
      split
      · rename_i h
        rw [h]
        rfl
      · rename_i h
        have positive : 0 < (w 3).toNat :=
          Nat.pos_of_ne_zero fun z => h (BitVec.toNat_eq.mpr z)
        rw [decide_eq_true positive]
        rfl

/-- Both host replies execute the two arguments, call, if, constant and
return. Work performed by the host is outside the guest instruction bill. -/
private def terminal (flag calls : Word) : Cost :=
  if flag = 0 then appendCost wordTest ret
  else
    let both := appendCost wordTest wordTest
    if calls = 0 then appendCost both ret else appendCost both ⟨6,2,1⟩

private def dispatch (p : Plan) (m : Machine) (host : List Word → Bool) (a : Access) :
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
def invokeMeter (p : Plan) (bytes : ByteArray) (mem : Words) (n steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (access : Access := {}) : Option Outcome × Cost :=
  match read p bytes with
  | .ok () => dispatch p ⟨Scalar.values ([n,steps,cells,frames,calls] ++ args),mem,false⟩ host access
  | .error _ => (none,zero)

theorem invokeMeter_invoke (p : Plan) (bytes : ByteArray) (mem : Words)
    (n steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (a : Access := {}) :
    (invokeMeter p bytes mem n steps cells frames calls args host a).1 =
      invoke p bytes mem n steps cells frames calls args host a := by
  rw [invokeMeter,invoke]
  cases read p bytes with
  | error => rfl
  | ok u =>
    cases u
    let m : Machine := ⟨Scalar.values ([n,steps,cells,frames,calls] ++ args),mem,false⟩
    change (dispatch p m host a).1 = (p.gates m.env).bind _
    simp only [dispatch,gateMeter_gates,meter_run]
    cases p.gates m.env with
    | none => rfl
    | some good =>
      cases good
      · rfl
      · cases run p m a <;> rfl

private theorem work_return (a : Cost) :
    appendCost (appendCost inputTest (priceTest a)) ret = totalCost a zero zero 9 := by
  simp only [appendCost,inputTest,priceTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem space_return (a b : Cost) :
    appendCost (appendCost (appendCost inputTest (priceTest a)) (priceTest b)) ret = totalCost a b zero 12 := by
  simp only [appendCost,inputTest,priceTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem frame_return (a b : Cost) :
    appendCost (appendCost (appendCost (appendCost inputTest (priceTest a)) (priceTest b)) wordTest) ret =
      totalCost a b zero 15 := by
  simp only [appendCost,inputTest,priceTest,wordTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem pass_return (a b body : Cost) (flag calls : Word) :
    appendCost (appendCost (appendCost (appendCost (appendCost inputTest (priceTest a)) (priceTest b)) wordTest)
      body) (terminal flag calls) =
    totalCost a b body (13 + (if flag = 0 then 5 else if calls = 0 then 8 else 12)) := by
  unfold terminal
  split <;> (try split) <;>
    simp only [appendCost,inputTest,priceTest,wordTest,ret,totalCost] <;>
    congr 1 <;> omega

private def billed (g : Option Bool × Cost) (body : Cost) (flag calls : Word) : Cost :=
  if g.1 = some true then appendCost (appendCost g.2 body) (terminal flag calls) else g.2

private theorem billed_tally (p : Plan) (xs args : List Word) (steps cells frames calls : Word)
    (len : xs.length < 2^32)
    (ok : (gateMeter p (initial xs args steps cells frames calls).env).1 ≠ none) :
    let s := initial xs args steps cells frames calls
    let pass := p.body.meter xs s
    billed (gateMeter p s.env) pass.2 ((pass.1.getD s).env p.result) calls =
      p.tally xs args steps cells frames calls := by
  let s := initial xs args steps cells frames calls
  have n : (s.env 0).toNat = xs.length := by
    simp only [s,initial_env]
    change (BitVec.ofNat 32 xs.length).toNat = xs.length
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt len]
  have w : s.env 1 = steps := by simp only [s,initial_env]; rfl
  have c : s.env 2 = cells := by simp only [s,initial_env]; rfl
  have f : s.env 3 = frames := by simp only [s,initial_env]; rfl
  dsimp only [s] at n w c f
  simp only [Plan.tally,gateMeter,n,w,c,f] at ok ⊢
  by_cases size : p.limit < xs.length
  · rw [ite_eq_left size,ite_eq_left size]
    rfl
  simp only [ite_eq_right size] at ok ⊢
  cases h : p.steps.eval (initial xs args steps cells frames calls).env with
  | none => rw [h] at ok; contradiction
  | some a =>
    simp only [h,Option.getD_some] at ok ⊢
    by_cases work : steps < a
    · simp only [ite_eq_left work]
      exact work_return _
    simp only [ite_eq_right work] at ok ⊢
    cases k : p.cells.eval (initial xs args steps cells frames calls).env with
    | none => rw [k] at ok; contradiction
    | some b =>
      simp only [k,Option.getD_some] at ok ⊢
      by_cases space : cells < b
      · simp only [ite_eq_left space]
        exact space_return _ _
      simp only [ite_eq_right space]
      by_cases depth : frames = 0
      · simp only [ite_eq_left depth]
        exact frame_return _ _
      · simp only [ite_eq_right depth]
        exact pass_return _ _ _ _ _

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

/-- Physical costs agree with the logical path bill. The memory premise
is conditional because the gate may deny admission without any load. -/
theorem invokeMeter_tally {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (xs args : List Word) (steps cells frames calls : Word)
    (mem : Words) (host : List Word → Bool) (len : xs.length < 2^32)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted xs.length (allowance steps cells frames) = true → Contains mem 0 xs) :
    let used := (e.provider.pass [xs] args).1.sink.high
    let observed := fun a =>
      invokeMeter c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args host a
    (observed {}).2 = c.plan.tally xs args steps cells frames calls ∧
    (observed (regions c.plan xs.length used)).2 = c.plan.tally xs args steps cells frames calls := by
  let s := initial xs args steps cells frames calls
  let m := start xs args steps cells frames calls mem
  let pass := c.plan.body.meter xs s
  let permit := e.admitted xs.length (allowance steps cells frames)
  have gate : (gateMeter c.plan m.env).1 = some permit :=
    (gateMeter_gates c.plan s.env).trans (c.gates xs args steps cells frames calls len)
  have price := billed_tally c.plan xs args steps cells frames calls len
    (fun bad => Option.some_ne_none _ (gate.symm.trans bad))
  have paid (a : Access) (ok : permit = true → ∃ out, meter c.plan m a = (some out,pass.2) ∧
      out.env c.plan.result = (pass.1.getD s).env c.plan.result ∧ out.env 4 = calls) :
      (invokeMeter c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args
        host a).2 = c.plan.tally xs args steps cells frames calls := by
    rw [invokeMeter,c.decoded,← initial_env]
    exact (dispatch_billed c.plan m host a _ _ _ gate ok).trans price
  have admitted (yes : permit = true) := prepared_meter c.toPrepared xs args steps cells frames
    calls mem arity ((e.admitted_iff _ _).mp yes).1 (loaded yes)
  constructor
  · apply paid
    intro yes
    obtain ⟨out,run,_,flag,quota⟩ := admitted yes
    exact ⟨out,run,flag,quota⟩
  · apply paid
    intro yes
    obtain ⟨out,_,run,flag,quota⟩ := admitted yes
    exact ⟨out,run,flag,quota⟩

end Lorenz.Plugin.Memory

namespace Lorenz.Plugin.Certificate
open Wasm (Word)

/-- The checked guest returns the source outcome and incurs the same
instruction, value stack and control label costs under both access policies.
The public bill bounds all three measurements. -/
theorem deployed_meter {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (xs args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32) (arity : args.length = e.provider.params.length)
    (loaded : e.admitted xs.length (allowance steps cells frames) = true → Memory.Contains mem 0 xs) :
    let used := (e.provider.pass [xs] args).1.sink.high
    let cost := c.plan.tally xs args steps cells frames calls
    let expected := (some (e.run xs args (allowance steps cells frames) calls.toNat host),cost)
    let measured := fun a =>
      Memory.invokeMeter c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args host a
    measured {} = expected ∧ measured (Memory.regions c.plan xs.length used) = expected ∧
      cost.Le c.bill.toCost := by
  obtain ⟨plain,checked⟩ := c.deployed xs args steps cells frames calls mem host len arity loaded
  obtain ⟨raw,watched⟩ :=
    Memory.invokeMeter_tally c xs args steps cells frames calls mem host len arity loaded
  have bound := (c.checked xs args steps cells frames calls host len arity).2
  refine ⟨Prod.ext ?_ raw,Prod.ext ?_ watched,bound⟩
  · exact (Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ _).trans plain
  · exact (Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ _).trans checked

end Lorenz.Plugin.Certificate
