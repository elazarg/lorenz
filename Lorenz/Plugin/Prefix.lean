import Lorenz.Plugin.GateCode
import Lorenz.Plugin.MemoryMeter

/-!
# Direct plugin admission from decoded Wasm instructions

The whole-module checker includes an independent decoding of the
selected entry prefix. Its interpreter takes only the ABI words. It
cannot access linear memory, run the suffix or contact the host.
-/
namespace Lorenz.Plugin.GateCode
open Wasm

private theorem sized {e : Entry} (c : Prepared e) : Sized c.plan := by
  refine ⟨c.readers.symm ▸ e.positive,?_,?_,?_⟩
  · refine Nat.le_trans ?_ c.regs.1
    rw [c.readers,c.arity]
    omega
  · rw [c.limit]
    exact c.limit_fits
  · rw [c.caps]
    exact c.shape.imp_right fun h => ⟨h.1,Nat.lt_of_le_of_lt h.2 c.limit_fits⟩

private theorem permit {e : Entry} (c : Prepared e)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = e.provider.readers.length) :
    let w := Scalar.values (arguments ns args steps cells frames calls)
    (Memory.gateMeter c.plan w).1 = some (e.admitted ns (allowance steps cells frames)) := by
  let w := Scalar.values (arguments ns args steps cells frames calls)
  obtain ⟨quote,gate⟩ := c.priced args steps cells frames calls ns len count
  dsimp only
  rw [Memory.gateMeter_gates]
  by_cases ok : Within ns e.limit e.caps
  · rw [Entry.admitted,ite_eq_left ok]
    exact c.plan.gates_quote w (e.quote ns) (gate.mpr ok) (quote.steps ok) (quote.cells ok) rfl
  · have fail : ¬ c.plan.accepts w := mt gate.mp ok
    simp only [Entry.admitted,ite_eq_right ok,Plan.gates,ite_eq_left fail,pure,w]

variable {e : Entry} {bytes : ByteArray} {k : Packing} {ports : Ports}

/-- Arbitrary ABI lengths, including excessive ones. On admission the
body receives the exact local environment and an empty operand stack.
On denial the function has already returned zero. Both cases have the
same measured instruction count and peaks as the high-level gate. -/
theorem admission (c : Certificate e bytes k ports)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) :
    let vs := arguments ns args steps cells frames calls
    let w := Scalar.values vs
    let ok := e.admitted ns (allowance steps cells frames)
    Prefix.invoke bytes (k.exportName c.plan) (code c.plan).length vs =
      some (if ok then .next (c.plan.gateEnv w) [] else .returned 0,
        (Memory.gateMeter c.plan w).2) := by
  have enough : 4 ≤ c.plan.arity := by rw [c.arity]; omega
  have size : (arguments ns args steps cells frames calls).length = c.plan.arity := by
    have := e.positive
    simp only [arguments,List.length_append,List.length_tail,List.length_map,
      List.length_cons,List.length_nil,arity,count,c.arity]
    omega
  have ok := permit c.toPrepared ns args steps cells frames calls len count
  have exactRun := code_run (sized c.toPrepared) enough _ {} _ ok
  have valid := readPorts_gate c.parsedPorts
  unfold checked at valid
  simp only [Prefix.invoke,valid,bind,Option.bind_some,size,guard,ite_true]
  exact exactRun

/-- On a denial the source-path tally for the entire invocation is
exactly the meter of the instruction prefix. This payment is covered
by both the length-specific and fixed-arity deployment ceilings. -/
theorem denied (c : Certificate e bytes k ports)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (refusal : e.admitted (sizes rs) (allowance steps cells frames) = false) :
    let vs := arguments (sizes rs) args steps cells frames calls
    let fee := c.plan.tally rs args steps cells frames calls
    Prefix.invoke bytes (k.exportName c.plan) (code c.plan).length vs = some (.returned 0,fee) ∧
      fee.Le (c.plan.boundAt (sizes rs)) ∧
      (c.plan.boundAt (sizes rs)).Le c.deployment.toCost := by
  have sized : (sizes rs).length = e.provider.readers.length := by simpa using count
  have under (x : Cost) : x.Le (ports.meter x) :=
    ⟨Nat.le_add_right _ _,Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨?_,c.plan.tally_le_boundAt rs args steps cells frames calls,
    (under _).trans (c.request_le_deployment _ sized)⟩
  have result := admission c _ args steps cells frames calls len sized arity
  have meter := permit c.toPrepared _ args steps cells frames calls len sized
  have same := Memory.dispatch_tally c.toPrepared rs args steps cells frames calls
    (fun _ => 0) (fun _ => false) len count arity
    (by simp [refusal]) {} (by simp [refusal])
  simp only [refusal,Bool.false_eq_true,ite_false] at result meter
  simp only [Memory.dispatch,Memory.start,initial_env,meter] at same
  rw [same] at result
  exact result

/-- Continue from the instruction result using the structured pass and
single publication handler. A return finishes the invocation immediately.
Only an empty operand stack permits entry into the body. -/
def resume (p : Plan) (mem : Memory.Words) (host : List Word → Bool) (a : Memory.Access) :
    Prefix.Trace → Option Outcome × Cost
  | some (.returned v,fee) => (some ⟨v.toNat,none⟩,fee)
  | some (.next w [],fee) =>
    let pass := Memory.executeMeter p a p.body p.first ⟨w,mem,false⟩
    let spent := appendCost fee pass.2
    match pass.1 with
    | none => (none,spent)
    | some out =>
      (some (Memory.finish p out host),
        appendCost spent (Memory.terminal (out.env p.result) (out.env 4)))
  | _ => (none,Memory.zero)

/-- The metered dispatcher can use the actual prefix result without
recomputing any gate decision or local. This includes arbitrary ABI
length words, unstaged memory and access policies causing later traps.
The pass and settlement still use their structured semantics. -/
theorem dispatch (c : Certificate e bytes k)
    (lens args : List Word) (steps cells frames calls : Word) (mem : Memory.Words)
    (host : List Word → Bool) (a : Memory.Access)
    (count : lens.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) :
    let vs := rawArguments lens args steps cells frames calls
    let result := Prefix.invoke bytes (k.exportName c.plan) (code c.plan).length vs
    Memory.dispatch c.plan (Memory.fromWords mem lens steps cells frames calls args) host a =
      resume c.plan mem host a result := by
  have len : span (lens.map BitVec.toNat) < 2^32 := by
    clear count
    induction lens with
    | nil => decide
    | cons x xs ih =>
      simp only [span,List.map_cons,List.foldr_cons,Nat.max_lt]
      exact ⟨x.isLt,ih⟩
  have names : (lens.map BitVec.toNat).length = e.provider.readers.length := by simp [count]
  have raw : (lens.map BitVec.toNat).map (BitVec.ofNat 32) = lens := by
    simp [List.map_map,Function.comp_def]
  have first := admission c _ args steps cells frames calls len names arity
  have gate := permit c.toPrepared _ args steps cells frames calls len names
  dsimp only at first gate ⊢
  rw [← raw_arguments,raw] at first gate
  simp only [first,Memory.dispatch,Memory.fromWords,gate]
  cases e.admitted (lens.map BitVec.toNat) (allowance steps cells frames) <;> rfl

end Lorenz.Plugin.GateCode
