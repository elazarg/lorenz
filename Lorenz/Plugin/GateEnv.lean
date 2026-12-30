import Lorenz.Plugin.Gate

/-!
# Correctness of the admission environment

The maximum is available even on a length denial. Once it is within the
deployment limit, the step and cell expressions compute exact source
prices. The space proof bounds the sum by the reserved input regions.
-/
namespace Lorenz.Plugin
open Wasm

theorem lengthArgument (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (i : Nat) (hi : i < ns.length) :
    Scalar.values (arguments ns args steps cells frames calls) (lenSlot i) =
      BitVec.ofNat 32 ns[i] := by
  cases ns with
  | nil => simp at hi
  | cons n ns =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < ns.length := by simpa using hi
      simp only [arguments,Scalar.values,lenSlot,Nat.add_comm 5,List.tail_cons,
        List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem_cons_succ]
      rw [List.getElem?_append_left (by simpa using h),List.getElem?_map,
        List.getElem?_eq_getElem h]
      rfl

/-- Word parameters follow the extra lengths. Unlike array payloads
they are already available before any admission test. -/
theorem wordArgument (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (pos : 0 < ns.length) (i : Nat) :
    Scalar.values (arguments ns args steps cells frames calls) (4 + ns.length + i) =
      args[i]?.getD 0 := by
  unfold arguments Scalar.values
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons,List.length_nil,List.length_map,List.length_tail]
  rw [show 4 + ns.length + i - 5 - (ns.length-1) = i by omega]

namespace Plan

theorem lengths_arguments (p : Plan) (ns : List Nat) (args : List Word)
    (steps cells frames calls : Word) (len : span ns < 2^32) (count : ns.length = p.readers) :
    p.lengths (Scalar.values (arguments ns args steps cells frames calls)) = ns := by
  apply List.ext_getElem
  · simp [lengths,count]
  intro i _ hi
  simp only [lengths,List.getElem_map,List.getElem_range]
  have small := Nat.lt_of_le_of_lt (span_mem (List.getElem_mem hi)) len
  rw [lengthArgument _ _ _ _ _ _ _ hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

/-- The extra temporary, when present, is beyond the input and stream locals. -/
theorem gateEnv_local (p : Plan) (w : Env) {i : Nat} (hi : i < p.slots) :
    p.gateEnv w i = w i := by
  unfold gateEnv
  split
  · rfl
  · rename_i many
    have ne : i ≠ p.top := by
      rw [top,ite_eq_right many,first]
      omega
    exact ite_eq_right ne

theorem lengths_gateEnv (p : Plan) (w : Env) (space : 4 + p.readers ≤ p.slots) :
    p.lengths (p.gateEnv w) = p.lengths w := by
  unfold lengths
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have inSlots : lenSlot i < p.slots := by cases i <;> simp only [lenSlot] <;> omega
  rw [gateEnv_local p w inSlots]

theorem lengths_fit (p : Plan) (w : Env) : span (p.lengths w) < 2^32 := by
  refine Nat.lt_of_le_of_lt ?_ (by decide : 2^32 - 1 < 2^32)
  apply span_le.mpr
  intro n h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_pred_of_lt (w (lenSlot i)).isLt

theorem gateEnv_top (p : Plan) (w : Env) (positive : 0 < p.readers) :
    (p.gateEnv w p.top).toNat = span (p.lengths w) := by
  by_cases small : p.readers ≤ 1
  · have one : p.readers = 1 := by omega
    simp [gateEnv,top,lengths,span,one,List.range_succ,lenSlot]
  · simp [gateEnv,small,store,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lengths_fit p w)]

end Plan

theorem sum_le_regions {ns : List Nat} {n : Nat} (ok : span ns ≤ n) :
    ns.sum ≤ ns.length * n := by
  induction ns with
  | nil => simp
  | cons x xs ih =>
    have parts := List.forall_mem_cons.mp (span_le.mp ok)
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (span_le.mpr parts.2)) parts.1

/-- The length test precedes either price test. Out-of-range lengths
cannot depend on an unproved interpretation of an overflowing price. -/
structure Prices (p : Plan) (e : Entry) (ns : List Nat) (v : Env) : Prop where
  size : (v p.top).toNat = span ns
  steps : span ns ≤ e.limit → ∃ t, p.steps.eval v = some t ∧ t.toNat = (e.quote ns).steps
  cells : span ns ≤ e.limit → ∃ c, p.cells.eval v = some c ∧ c.toNat = (e.quote ns).cells

theorem prices {p : Plan} {e : Entry} (ns : List Nat) (args : List Word)
    (steps cells frames calls : Word) (len : span ns < 2^32)
    (count : ns.length = e.provider.readers.length)
    (readers : p.readers = e.provider.readers.length)
    (arity : p.arity = 4 + e.provider.readers.length + e.provider.params.length)
    (regs : p.arity ≤ p.slots) (limit : p.limit = e.limit)
    (time : workPrice p e = some p.steps) (space : roomPrice p e = some p.cells)
    (clock : e.work.eval e.limit < 2^32)
    (room : p.readers * p.limit + e.provider.width e.limit ≤ 2^30) :
    Prices p e ns (p.gateEnv (Scalar.values (arguments ns args steps cells frames calls))) := by
  let w := Scalar.values (arguments ns args steps cells frames calls)
  have positive : 0 < p.readers := readers.symm ▸ e.positive
  have lengths : p.lengths (p.gateEnv w) = ns := by
    rw [p.lengths_gateEnv w (by omega)]
    exact p.lengths_arguments ns args steps cells frames calls len (count.trans readers.symm)
  have top : ((p.gateEnv w) p.top).toNat = span (p.lengths (p.gateEnv w)) := by
    rw [p.lengths_gateEnv w (by omega)]
    exact p.gateEnv_top w positive
  refine ⟨by rw [top,lengths],?_,?_⟩
  · intro le
    have ok := workPrice_sound time readers (p.gateEnv w) top
    rw [lengths] at ok
    obtain ⟨t,ev,exactValue⟩ := ok
    rw [Entry.work_eval] at clock
    have fits := Nat.add_le_add (e.provider.costAt_le ns (span_le.mp le)) (Nat.le_refl 4)
    exact ⟨t,ev,exactValue (Nat.lt_of_le_of_lt fits clock)⟩
  · intro le
    have ok := roomPrice_sound space readers (p.gateEnv w) top
    rw [lengths] at ok
    have total : ns.sum ≤ p.readers * p.limit := by
      rw [readers,← count,limit]
      exact sum_le_regions le
    have fits := Nat.le_trans (Nat.add_le_add total (e.provider.widthAt_le ns (span_le.mp le))) room
    obtain ⟨c,ev,exactValue⟩ := ok
    exact ⟨c,ev,exactValue (Nat.lt_of_le_of_lt fits (by decide))⟩

end Lorenz.Plugin
