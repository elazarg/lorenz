import Lorenz.Plugin.Pipeline.Admission
import Lorenz.Plugin.Lookup.Deployed

/-!
# Connecting the wrapper prefix to the structured helpers

Keep the continuation arbitrary until the gate succeeds. In particular,
it may perform a typed lookup, hit an access trap, or call a publisher.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm

/-- A denied wrapper returns before entering the effectful continuation.
The continuation owns all work starting at the first argument load. -/
def resume {α} (denied : α) (body : Env → Option α × Cost) :
    Prefix.Trace → Option α × Cost
  | some (.returned v,fee) => (if v = 0 then some denied else none,fee)
  | some (.next w [],fee) =>
    let r := body w
    (r.1,appendCost fee r.2)
  | _ => (none,Memory.zero)

variable {c : Pipeline} {bytes : ByteArray} {ports : Ports} {lookup : Option Lookup.Spec}

theorem Certificate.resume {α} (a : Certificate c bytes ports lookup)
    (lens args : List Word) (steps cells frames calls : Word)
    (count : lens.length = c.readers) (arity : args.length = c.params)
    (denied : α) (body : Env → Option α × Cost) :
    let m := a.image
    let vs := rawArguments lens args steps cells frames calls
    let w := Scalar.values vs
    let g := Memory.gateMeter m.gate w m.saves
    let result := Prefix.invokeWrapper bytes m.gate.exportName m.gateCode.length vs
    Pipeline.resume denied body result =
      match g.1 with
      | none => (none,g.2)
      | some false => (some denied,g.2)
      | some true =>
        let v := Saves.values (m.gate.gateEnv w) m.gate.arity m.saves.all
        let r := body v
        (r.1,appendCost g.2 r.2) := by
  have len : span (lens.map BitVec.toNat) < 2^32 := by
    clear count
    induction lens with
    | nil => decide
    | cons x xs ih =>
      simp only [span,List.map_cons,List.foldr_cons,Nat.max_lt]
      exact ⟨x.isLt,ih⟩
  have names : (lens.map BitVec.toNat).length = c.readers := by simp [count]
  have raw : (lens.map BitVec.toNat).map (BitVec.ofNat 32) = lens := by
    simp [List.map_map,Function.comp_def]
  have first := a.admission _ args steps cells frames calls len names arity
  have gate := a.gates _ args steps cells frames calls len names arity
  dsimp only at first gate ⊢
  rw [← raw_arguments,raw] at first gate
  change a.image.gate.gates _ a.image.saves = _ at gate
  rw [first,Memory.gateMeter_gates _ _ a.image.saves,gate]
  cases c.admitted (lens.map BitVec.toNat) args (allowance steps cells frames) <;> rfl

theorem Certificate.resume_single (a : Certificate c bytes)
    (lens args : List Word) (steps cells frames calls : Word) (mem : Memory.Words)
    (host : List Word → Bool) (mask : Watch) (count : lens.length = c.readers)
    (arity : args.length = c.params) :
    let m := a.image
    let vs := rawArguments lens args steps cells frames calls
    let result := Prefix.invokeWrapper bytes m.gate.exportName m.gateCode.length vs
    Pipeline.resume ⟨0,none⟩ (fun w => m.route.execute m.middle host w mem mask) result =
      invokeMeter m bytes mem lens steps cells frames calls args host mask := by
  dsimp only
  rw [invokeMeter,a.decoded]
  exact a.resume lens args steps cells frames calls count arity _ _

theorem Certificate.resume_lookup {s : Lookup.Spec} (a : Certificate c bytes ports (some s))
    (lens args : List Word) (steps cells frames calls : Word) (mem : Memory.Words)
    (queries : Lookup.Host) (host : Delivery.Host) (mask : Watch)
    (count : lens.length = c.readers) (arity : args.length = c.params) :
    let m := a.image
    let vs := rawArguments lens args steps cells frames calls
    let result := Prefix.invokeWrapper bytes m.gate.exportName m.gateCode.length vs
    Pipeline.resume Lookup.denied
        (fun w => Lookup.execute s ports m.route m.middle w mem queries host mask) result =
      Lookup.invoke s ports m bytes mem lens steps cells frames calls args queries host mask := by
  dsimp only
  rw [Lookup.invoke,a.parsedLookup]
  exact a.resume lens args steps cells frames calls count arity _ _

end Lorenz.Plugin.Pipeline
