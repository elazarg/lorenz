import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.GateEnv
import Lorenz.Plugin.Saves

/-!
# Routing arguments through a sequence of private passes

The wrapper reuses one local for the latest length. Each pass consumes
a prefix of the remaining external lengths and a prefix of the remaining
word arguments. Both segments and the grants lie below that local.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm (Word Env)

structure Slots where
  head : Nat
  prior : Nat
  word : Nat
  deriving DecidableEq, Repr

namespace Slots

def args (s : Slots) (p : Plan) : List Nat :=
  [s.head,1,2,3,4] ++ List.range' (4+s.prior) (p.readers-1) ++
    List.range' s.word (p.arity-(4+p.readers))

def next (s : Slots) (middle : Nat) (p : Plan) : Slots :=
  ⟨middle,s.prior+(p.readers-1),s.word+(p.arity-(4+p.readers))⟩

def start (g : Plan) : Slots := ⟨0,1,4+g.readers⟩

structure Ready (s : Slots) (middle : Nat) (w : Env) (rs : Stream.Readers)
    (args : List Word) (steps cells frames calls : Word) : Prop where
  header : [s.head,1,2,3,4].map w =
    [BitVec.ofNat 32 ((sizes rs).headD 0),steps,cells,frames,calls]
  lengths : (List.range' (4+s.prior) (rs.length-1)).map w =
    (sizes rs).tail.map (BitVec.ofNat 32)
  params : (List.range' s.word args.length).map w = args
  grantsBelow : 4 < middle
  lengthsBelow : 4+s.prior+(rs.length-1) ≤ middle
  paramsBelow : s.word+args.length ≤ middle

private theorem split_range (w : Env) (base k n : Nat) :
    (List.range' base (k+n)).map w =
      (List.range' base k).map w ++ (List.range' (base+k) n).map w := by
  rw [← List.map_append,← List.range'_append (s := base) (m := k) (n := n)]
  simp

private theorem take_range {w : Env} {base n k : Nat} {xs : List Word}
    (segment : (List.range' base n).map w = xs) (fit : k ≤ n) :
    (List.range' base k).map w = xs.take k := by
  have all := split_range w base k (n-k)
  rw [Nat.add_sub_of_le fit,segment] at all
  rw [all,List.take_left' (by simp)]

private theorem drop_range {w : Env} {base n middle : Nat} {xs : List Word}
    (segment : (List.range' base n).map w = xs) (below : base+n ≤ middle)
    (k : Nat) (v : Word) :
    (List.range' (base+k) (n-k)).map (Wasm.store w middle v) = xs.drop k := by
  rw [← segment,← List.map_drop,List.drop_range',Nat.mul_one]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range'_1.mp hi
  exact ite_eq_right (by omega)

/-- Before the first call, the gate has preserved all the arguments. -/
theorem ready (g : Plan) (saves : List Wasm.Expr) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (pos : 0 < rs.length)
    (count : g.readers = rs.length) (arity : g.arity = 4+g.readers+args.length)
    (slots : g.arity ≤ g.slots) :
    (start g).Ready g.arity
      (Saves.values (g.gateEnv (initial rs args steps cells frames calls).env) g.arity saves)
      rs args steps cells frames calls := by
  let w := Saves.values (g.gateEnv (initial rs args steps cells frames calls).env) g.arity saves
  have all : (List.range' 0 (5+(rs.length-1+args.length))).map w =
      arguments (sizes rs) args steps cells frames calls := by
    apply List.ext_getElem
    · simp [arguments]; omega
    intro i hi hj
    simp only [List.length_map,List.length_range'] at hi
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,w]
    rw [Saves.values_before _ _ _ (by omega),g.gateEnv_local _ (by omega),initial_env,
      Scalar.values,List.getElem?_eq_getElem hj]
    rfl
  rw [split_range,split_range w (0+5),arguments] at all
  obtain ⟨header,tail⟩ := List.append_inj all (by simp)
  obtain ⟨lengths,params⟩ := List.append_inj tail (by simp)
  refine ⟨header,lengths,?_,by omega,?_,?_⟩
  · change (List.range' (4+g.readers) args.length).map w = _
    rw [show 4+g.readers = 0+5+(rs.length-1) by omega]
    exact params
  · simp only [start]; omega
  · simp only [start]; omega

variable {s : Slots} {middle : Nat} {w : Env} {rs : Stream.Readers} {args : List Word}
  {steps cells frames calls : Word}

/-- Each helper sees the ordinary packet for its own reader and parameter prefixes. -/
theorem Ready.take (h : s.Ready middle w rs args steps cells frames calls)
    (p : Plan) {k : Nat} (arity : p.arity = 4+p.readers+k) (pos : 0 < p.readers)
    (count : p.readers ≤ rs.length) (params : k ≤ args.length) :
    (s.args p).map w = arguments (sizes (rs.take p.readers)) (args.take k)
      steps cells frames calls := by
  have front : (sizes (rs.take p.readers)).headD 0 = (sizes rs).headD 0 ∧
      (sizes (rs.take p.readers)).tail = (sizes rs).tail.take (p.readers-1) := by
    cases n : p.readers with
    | zero => omega
    | succ n => cases rs <;> simp [sizes,List.map_take]
  rw [Slots.args,List.map_append,List.map_append,h.header,arity,Nat.add_sub_cancel_left,
    take_range h.lengths (Nat.sub_le_sub_right count 1),take_range h.params params,
    arguments,front.1,front.2,List.map_take,List.append_assoc]

/-- Only the first length is replaced. Grants and all unread arguments
survive the write to the reused local. -/
theorem Ready.next (h : s.Ready middle w rs args steps cells frames calls)
    (p : Plan) {k : Nat} (arity : p.arity = 4+p.readers+k) (pos : 0 < p.readers)
    (count : p.readers ≤ rs.length) (params : k ≤ args.length) (xs : List Word) :
    (s.next middle p).Ready middle (Wasm.store w middle (BitVec.ofNat 32 xs.length))
      (xs :: rs.drop p.readers) (args.drop k) steps cells frames calls := by
  let v := BitVec.ofNat 32 xs.length
  have fixed : [1,2,3,4].map (Wasm.store w middle v) = [1,2,3,4].map w := by
    apply List.map_congr_left
    intro i hi
    have := h.grantsBelow
    simp at hi
    exact ite_eq_right (by omega)
  have used : p.arity - (4+p.readers) = k := by omega
  refine ⟨?_,?_,?_,h.grantsBelow,?_,?_⟩
  · change (Wasm.store w middle v middle) :: [1,2,3,4].map (Wasm.store w middle v) =
      v :: [steps,cells,frames,calls]
    rw [fixed,(List.cons.inj h.header).2]
    simp [Wasm.store]
  · have tail := drop_range h.lengths h.lengthsBelow (p.readers-1) v
    rw [← List.map_drop,List.drop_tail,Nat.sub_add_cancel pos] at tail
    simpa only [Slots.next,List.length_cons,List.length_drop,Nat.add_sub_cancel,sizes,
      List.map_cons,List.tail_cons,List.map_drop,Nat.add_assoc,v,
      show rs.length-1-(p.readers-1) = rs.length-p.readers by omega] using tail
  · simp only [Slots.next,used,List.length_drop]
    exact drop_range h.params h.paramsBelow k v
  · have := h.lengthsBelow
    simp only [Slots.next,List.length_cons,List.length_drop]
    omega
  · have := h.paramsBelow
    simp only [Slots.next,used,List.length_drop]
    omega

end Slots
end Lorenz.Plugin.Pipeline
