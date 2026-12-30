import Lorenz.Plugin.Chain.Image
import Lorenz.Plugin.Memory
import Lorenz.Plugin.GateEnv

/-!
# Calling both private functions with the wrapper's actual locals

The gate may write a temporary beyond its arguments. After the first
call, the wrapper stores the returned length at the first free local.
Neither operation changes any external argument.
-/
namespace Lorenz.Plugin.Chain.Image
open Wasm (Word Env)
open Memory (Machine Words)

def firstState (m : Image) (before : Machine) : Machine :=
  ⟨Scalar.values (m.firstArgs.map (m.gate.gateEnv before.env)),before.mem,false⟩

def lastState (m : Image) (before done : Machine) : Machine :=
  ⟨Scalar.values (m.lastArgs.map (Wasm.store (m.gate.gateEnv before.env)
    m.middle (done.env m.first.slots))),done.mem,false⟩

/-- The parts of the image header that determine argument routing. -/
structure Args (c : Chain) (m : Image) : Prop where
  gateArity : m.gate.arity = c.arity
  gateSlots : m.gate.slots = m.gate.arity
  gateReaders : m.gate.readers = c.readers
  firstReaders : m.first.readers = c.cut
  firstArity : m.first.arity = 4 + c.cut + c.splitAt
  lastReaders : m.last.readers = c.last.provider.readers.length
  lastArity : m.last.arity = 4 + c.last.provider.readers.length + c.last.provider.params.length

/-- Selecting consecutive local indices recovers the corresponding
segment of the original arguments, including an empty segment. -/
private theorem segment {w : Env} {packet : List Word}
    (same : ∀ i, i < packet.length → w i = Scalar.values packet i)
    (pre xs post : List Word) (split : packet = pre ++ xs ++ post) :
    (List.range' pre.length xs.length).map w = xs := by
  subst packet
  apply List.ext_getElem
  · simp
  intro i hi hx
  simp only [List.getElem_map,List.getElem_range',Nat.one_mul]
  rw [same _ (by simp only [List.length_append]; omega),Scalar.values,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hx]
  rfl

private def lengths (rs : Stream.Readers) := (sizes rs).map (BitVec.ofNat 32)

private theorem pieces (c : Chain) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (count : rs.length = c.readers)
    (arity : args.length = c.params) (w : Env)
    (same : ∀ i, i < c.arity → w i = (initial rs args steps cells frames calls).env i) :
    (List.range (4 + c.cut)).map w =
      arguments (sizes (rs.take c.cut)) [] steps cells frames calls ∧
    [1,2,3,4].map w = [steps,cells,frames,calls] ∧
    (List.range' (4 + c.cut) (c.last.provider.readers.length - 1)).map w =
      lengths (rs.drop c.cut) ∧
    (List.range' (4 + c.readers) c.splitAt).map w = args.take c.splitAt ∧
    (List.range' (4 + c.readers + c.splitAt) c.last.provider.params.length).map w =
      args.drop c.splitAt := by
  let packet := arguments (sizes rs) args steps cells frames calls
  let front := arguments (sizes (rs.take c.cut)) [] steps cells frames calls
  let back := lengths (rs.drop c.cut)
  have cut : 0 < c.cut := c.first.positive
  have taken : (rs.take c.cut).length = c.cut := by
    rw [List.length_take_of_le (by rw [count,Chain.readers]; omega)]
  have hs : 0 < (sizes (rs.take c.cut)).length := by simp [taken,cut]
  have flen : front.length = 4 + c.cut := by
    simp [front,arguments,taken]
    omega
  have blen : back.length = c.last.provider.readers.length - 1 := by
    simp [back,lengths,count,Chain.readers]
  have split : packet = front ++ back ++ args := by
    unfold packet
    conv => lhs; rw [← List.take_append_drop c.cut rs]
    rw [sizes,List.map_append]
    change arguments (sizes (rs.take c.cut) ++ sizes (rs.drop c.cut)) args _ _ _ _ = _
    unfold front back lengths
    cases h : sizes (rs.take c.cut) with
    | nil => simp [h] at hs
    | cons a as => simp [arguments,List.append_assoc]
  have full : (front ++ back).length = 4 + c.readers := by
    rw [List.length_append,flen,blen,Chain.readers,Nat.add_assoc]
  have size : packet.length = c.arity := by
    rw [split,List.length_append,full,arity,Chain.arity]
  have agree : ∀ i, i < packet.length → w i = Scalar.values packet i := by
    rw [size]
    simpa only [packet,initial_env] using same
  have alen : (args.take c.splitAt).length = c.splitAt :=
    List.length_take_of_le (by rw [arity,Chain.params]; omega)
  have zlen : (args.drop c.splitAt).length = c.last.provider.params.length := by
    simp [arity,Chain.params]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := segment agree [] front (back ++ args) (by simp [split,List.append_assoc])
    simpa only [List.length_nil,flen,List.range_eq_range'] using h
  · exact segment agree [BitVec.ofNat 32 ((sizes rs).headD 0)] [steps,cells,frames,calls]
      ((sizes rs).tail.map (BitVec.ofNat 32) ++ args) rfl
  · simpa only [flen,blen] using segment agree front back args split
  · have h := segment agree (front ++ back) (args.take c.splitAt) (args.drop c.splitAt)
      (by rw [List.append_assoc,List.take_append_drop,split])
    simpa only [full,alen] using h
  · have h := segment agree ((front ++ back) ++ args.take c.splitAt) (args.drop c.splitAt) []
      (by rw [List.append_nil,List.append_assoc,List.take_append_drop,split])
    rw [List.length_append,full,alen,zlen] at h
    exact h

namespace Args

variable {c : Chain} {m : Image} (h : Args c m)
include h

theorem prefixArgs_eq : m.prefixArgs = c.splitAt := by
  rw [prefixArgs,h.firstArity,h.firstReaders,Nat.add_sub_cancel_left]

private theorem gate (w : Env) {i : Nat} (lt : i < c.arity) : m.gate.gateEnv w i = w i :=
  m.gate.gateEnv_local w (by rw [h.gateSlots,h.gateArity]; exact lt)

theorem firstState_eq (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Words) (count : rs.length = c.readers) (arity : args.length = c.params) :
    m.firstState (Memory.start rs args steps cells frames calls mem) =
      Memory.start (rs.take c.cut) (args.take c.splitAt) steps cells frames calls mem := by
  let w := m.gate.gateEnv (initial rs args steps cells frames calls).env
  obtain ⟨front,_,_,left,_⟩ := pieces c rs args steps cells frames calls count arity w
    (fun _ lt => h.gate _ lt)
  have pick : m.firstArgs.map w =
      arguments (sizes (rs.take c.cut)) (args.take c.splitAt) steps cells frames calls := by
    rw [firstArgs,List.map_append,h.firstReaders,h.gateReaders,h.prefixArgs_eq,front,left]
    simp [arguments]
  unfold firstState Memory.start
  rw [initial_env (rs.take c.cut)]
  exact congrArg (fun ws => Machine.mk (Scalar.values ws) mem false) pick

theorem lastState_eq (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Words) (count : rs.length = c.readers) (arity : args.length = c.params)
    (done : Machine) (xs : List Word) (size : done.env m.first.slots = BitVec.ofNat 32 xs.length) :
    m.lastState (Memory.start rs args steps cells frames calls mem) done =
      Memory.start (xs :: rs.drop c.cut) (args.drop c.splitAt) steps cells frames calls done.mem := by
  let v := (initial rs args steps cells frames calls).env
  let w := Wasm.store (m.gate.gateEnv v) m.middle (done.env m.first.slots)
  have same (i : Nat) (lt : i < c.arity) : w i = v i := by
    have ne : i ≠ m.middle := by rw [middle,h.gateArity]; exact Nat.ne_of_lt lt
    simp only [w,Wasm.store,ite_eq_right ne,h.gate _ lt]
  have mid : w m.middle = BitVec.ofNat 32 xs.length := by simp [w,Wasm.store,size]
  obtain ⟨_,grants,back,_,right⟩ := pieces c rs args steps cells frames calls count arity w same
  have pick : m.lastArgs.map w =
      arguments (sizes (xs :: rs.drop c.cut)) (args.drop c.splitAt) steps cells frames calls := by
    rw [lastArgs,List.map_append,List.map_append,List.map_cons,mid,grants,
      h.firstReaders,h.lastReaders,h.gateReaders,h.prefixArgs_eq,h.lastArity,
      Nat.add_sub_cancel_left,back,right]
    rfl
  unfold lastState Memory.start
  rw [initial_env (xs :: rs.drop c.cut)]
  exact congrArg (fun ws => Machine.mk (Scalar.values ws) done.mem false) pick

end Args

end Lorenz.Plugin.Chain.Image
