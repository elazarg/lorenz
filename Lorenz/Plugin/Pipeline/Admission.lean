import Lorenz.Plugin.Pipeline.Certificate
import Lorenz.Plugin.Pipeline.Gate
import Lorenz.Plugin.GateCode

/-!
# Pipeline admission from the exported wrapper

External lengths, grants and word parameters determine the gate. The
evaluation covers shared price assignments, including a second batch
executed only after the step test. No helper or host is invoked here.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm

private theorem short (ns : List Nat) : span ns < 2^32 ↔ ∀ n ∈ ns, n < 2^32 := by
  induction ns with
  | nil => simp [span]
  | cons n ns ih =>
    change max n (span ns) < 2^32 ↔ _
    rw [Nat.max_lt,ih,List.forall_mem_cons]

/-- A later stage may have a larger private limit. Each external
capacity must fit its own i32 comparison. -/
private theorem caps_fit {c : Pipeline} (code : Lowered c) (sized : c.Sized) :
    c.caps = [] ∨ c.caps.length = c.readers ∧ span c.caps < 2^32 := by
  induction code with
  | last a =>
    rw [caps,readers]
    exact a.shape.imp_right fun h =>
      ⟨h.1.trans a.readers,Nat.lt_of_le_of_lt h.2 a.limit_fits⟩
  | @more e t a rest ih =>
    obtain ⟨⟨_,shape⟩,tail⟩ := sized
    rw [caps,readers]
    rcases shape with ⟨left,right⟩ | ⟨len,head⟩
    · left; simp [left,right]
    rcases ih tail with empty | ⟨total,small⟩
    · simp [empty] at head
    refine Or.inr ⟨by rw [List.length_append,List.length_drop,len,total],?_⟩
    apply (short _).mpr
    intro n mem
    rcases List.mem_append.mp mem with here | there
    · rcases a.shape with empty | ⟨_,h⟩
      · simp [empty] at here
      exact Nat.lt_of_le_of_lt (Nat.le_trans (span_mem here) h) a.limit_fits
    exact (short _).mp small n (List.mem_of_mem_drop there)

variable {c : Pipeline} {bytes : ByteArray} {ports : Ports} {lookup : Option Lookup.Spec}

private theorem sizedGate (a : Prepared c) : GateCode.Sized a.image.gate := by
  refine ⟨c.readers_pos,?_,a.first_lt,caps_fit a.code a.sized⟩
  change 4 + c.readers ≤ c.arity + a.saves.all.length
  unfold arity
  omega

theorem Certificate.wrapper (a : Certificate c bytes ports lookup) :
    Prefix.decodeWrapper bytes a.image.gate.exportName a.image.gateCode.length =
      some (a.image.wrapper ports lookup) := by
  cases lookup with
  | none => exact checkGate_valid a.parsedPorts
  | some _ => exact readLookup_gate a.parsedLookup

theorem Certificate.admission (a : Certificate c bytes ports lookup)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = c.readers) (arity : args.length = c.params) :
    let m := a.image
    let p := m.gate
    let vs := arguments ns args steps cells frames calls
    let w := Scalar.values vs
    let ok := c.admitted ns args (allowance steps cells frames)
    let v := Saves.values (p.gateEnv w) p.arity m.saves.all
    Prefix.invokeWrapper bytes p.exportName m.gateCode.length vs =
      some (if ok then .next v [] else .returned 0, (Memory.gateMeter p w m.saves).2) := by
  let w := Scalar.values (arguments ns args steps cells frames calls)
  let p := a.image.gate
  have enough : 4 ≤ p.arity := by change 4 ≤ 4 + c.readers + c.params; omega
  have size : (arguments ns args steps cells frames calls).length = p.arity := by
    change _ = 4 + c.readers + c.params
    have pos := c.readers_pos
    simp only [arguments,List.length_append,List.length_tail,List.length_map,
      List.length_cons,List.length_nil,arity,count]
    omega
  have ok : (Memory.gateMeter p w a.image.saves).1 =
      some (c.admitted ns args (allowance steps cells frames)) := by
    rw [Memory.gateMeter_gates p w a.image.saves]
    exact a.gates ns args steps cells frames calls len count arity
  have exactRun := GateCode.code_run (sizedGate a.toPrepared) enough w a.image.saves _ ok
  dsimp only
  simp only [Prefix.invokeWrapper,a.wrapper,Image.wrapper,bind,Option.bind_some,
    guard,show (arguments ns args steps cells frames calls).length = a.image.gate.arity from size,
    ite_true]
  rw [Image.gateCode]
  change Prefix.run _ w [] = _
  rw [exactRun]
  split
  · rename_i accepted
    have valid := (admitted_iff _ _ _ _).mp accepted
    obtain ⟨u,v,early,late,_⟩ := a.priced ns args steps cells frames calls valid.1 count arity
    simp only [Prepared.image] at early late
    simp only [GateCode.environment,Saves.values,Batches.all,Saves.append,Prepared.image,
      Option.bind_some,Option.getD_some,w,early,late]
  · rfl

end Lorenz.Plugin.Pipeline
