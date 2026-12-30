import Lorenz.Plugin.GatePattern
import Lorenz.Plugin.GateMeter

/-!
# Admission instructions for lengths and capacities

The first test needs both a maximum over the input lengths and, for
nonuniform layouts, one comparison per input. Expand it to independent
stack instructions and prove the exact operations and stack depth of
each component. The maximum temporary must not alias any input local.
-/
namespace Lorenz.Plugin.GateCode
open Wasm Wasm.Prefix

private def lengths (w : Env) (slots : List Nat) :=
  slots.map fun i => (w i).toNat

private theorem larger_run (top i : Nat) (w : Env) :
    run (expr (larger top i) ++ [.set top]) w [] =
      some (.next (store w top (BitVec.ofNat 32 (max (w top).toNat (w i).toNat))) [],⟨6,2,1⟩) := by
  let v := BitVec.ofNat 32 (max (w top).toNat (w i).toNat)
  have eval : (larger top i).eval w = some v := by
    by_cases h : (w top).toNat < (w i).toNat
    · simp [larger,Expr.eval,Bin.apply,truth,BitVec.lt_def,h,v,Nat.max_eq_right (Nat.le_of_lt h)]
    · simp [larger,Expr.eval,Bin.apply,truth,BitVec.lt_def,h,v,Nat.max_eq_left (Nat.le_of_not_gt h)]
  have fee : (larger top i).spent w = ⟨5,2,1⟩ := by
    simp only [larger,Expr.spent]
    split <;> rfl
  have put : run [.set top] w [v] = some (.next (store w top v) [],⟨1,0,0⟩) := by
    rw [single,step]; rfl
  rw [seq (expr_run eval []) put,fee]
  rfl

private def loopCost (n : Nat) : Cost :=
  if n = 0 then ⟨0,0,0⟩ else ⟨6*n,2,1⟩

private theorem maxima_run (top : Nat) (is : List Nat) (w : Env) (a : Word)
    (apart : ∀ i ∈ is, i ≠ top) :
    run (maxima top is) (store w top a) [] =
      some (.next (store w top (BitVec.ofNat 32 (max a.toNat (span (lengths w is))))) [],
        loopCost is.length) := by
  induction is generalizing a with
  | nil => simp [maxima,run,loopCost,lengths,span]
  | cons i is ih =>
    let b := BitVec.ofNat 32 (max a.toNat (w i).toNat)
    have put := larger_run top i (store w top a)
    have eq : store (store w top a) top
        (BitVec.ofNat 32 (max (store w top a top).toNat (store w top a i).toNat)) =
        store w top b := by
      funext k
      by_cases h : k = top <;> simp [store,b,apart i (by simp),h]
    rw [eq] at put
    rw [maxima, seq put (ih b (fun j h => apart j (by simp [h])))]
    have small : max a.toNat (w i).toNat < 2^32 := Nat.max_lt.mpr ⟨a.isLt,(w i).isLt⟩
    have cost : combine ⟨6,2,1⟩ (loopCost is.length) = loopCost (i::is).length := by
      simp only [combine,loopCost,List.length_cons]
      split <;> simp <;> omega
    rw [cost]
    simp [lengths,span,b,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.max_assoc]

private theorem slots_lengths (p : Plan) (w : Env) :
    lengths w (slots p) = p.lengths w := by
  simp [lengths,slots,List.map_map,Function.comp_def,Plan.lengths]

private def longestCost (p : Plan) : Cost :=
  if p.readers ≤ 1 then ⟨0,0,0⟩ else ⟨p.longestOps,2,1⟩

private theorem longest_run (p : Plan) (w : Env) (space : 4 + p.readers ≤ p.slots) :
    run (longest p) w [] = some (.next (p.gateEnv w) [],longestCost p) := by
  by_cases short : p.readers ≤ 1
  · simp [longest,Plan.gateEnv,longestCost,short,run]
  have apart : ∀ i ∈ (slots p).tail, i ≠ p.top := by
    intro i h
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h)
    have := List.mem_range.mp mem
    rw [Plan.top,ite_eq_right short,Plan.first]
    cases j <;> simp only [lenSlot] <;> omega
  have put : run [.get 0,.set p.top] w [] =
      some (.next (store w p.top (w 0)) [], ⟨2,1,0⟩) := rfl
  have full : p.lengths w = (w 0).toNat :: lengths w (slots p).tail := by
    rw [← slots_lengths]
    unfold slots
    cases h : p.readers with
    | zero => omega
    | succ n => rw [List.range_succ_eq_map]; rfl
  have cost : combine ⟨2,1,0⟩ (loopCost (slots p).tail.length) = longestCost p := by
    simp [combine,slots,loopCost,longestCost,Plan.longestOps,short,
      show p.readers - 1 ≠ 0 by omega]
  rw [longest,ite_eq_right short,seq put (maxima_run _ _ _ _ apart),cost]
  rw [Plan.gateEnv,ite_eq_right short,full]
  rfl

private theorem above_run (w : Env) (i n : Nat) (h : n < 2^32) (s : Stack) :
    run (expr (above i n)) w s =
      some (.next w (truth (!decide ((w i).toNat ≤ n)) :: s), ⟨3,s.length+2,0⟩) := by
  have good : (above i n).eval w = some (truth (!decide ((w i).toNat ≤ n))) := by
    simp [above,Expr.eval,Bin.apply,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
    by_cases le : (w i).toNat ≤ n
    · simp [le,Nat.not_lt.mpr le]
    · simp [le,Nat.lt_of_not_ge le]
  exact expr_run good s

private theorem allows_cons (x c : Nat) (xs cs : List Nat) (n : xs.length = cs.length) :
    Caps.allows (c::cs) (x::xs) = (decide (x ≤ c) && Caps.allows cs xs) := by
  cases cs with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp n
    subst xs
    rfl
  | cons => rfl

private theorem or_run (w : Env) (x y : Bool) :
    run [.bin .bor] w [truth y,truth x] = some (.next w [truth (x || y)],⟨1,1,0⟩) := by
  cases x <;> cases y <;> rfl

private def testsCost (n : Nat) : Cost := ⟨4*n,if n = 0 then 0 else 3,0⟩

private theorem tests_run (is cs : List Nat) (w : Env) (bad : Bool)
    (fit : span cs < 2^32) (shape : cs = [] ∨ cs.length = is.length) :
    run (tests is cs) w [truth bad] =
      some (.next w [truth (bad || !Caps.allows cs (lengths w is))], testsCost cs.length) := by
  induction cs generalizing is bad with
  | nil => cases is <;> simp [tests,run,testsCost]
  | cons c cs ih =>
    cases is with
    | nil => simp at shape
    | cons i is =>
      have len : cs.length = is.length := by simpa using shape
      have small : max c (span cs) < 2^32 := fit
      let next := bad || !decide ((w i).toNat ≤ c)
      have test := seq (above_run w i c (Nat.max_lt.mp small).1 [truth bad])
        (or_run w bad _)
      have cost : combine (combine ⟨3,[truth bad].length+2,0⟩ ⟨1,1,0⟩) (testsCost cs.length) =
          testsCost (c::cs).length := by
        simp [combine,testsCost] <;> split <;> simp <;> omega
      rw [tests,seq test (ih is next (Nat.max_lt.mp small).2 (.inr len)),cost]
      have tail : (lengths w is).length = cs.length := by simp [lengths,len]
      rw [show lengths w (i::is) = (w i).toNat :: lengths w is from rfl, allows_cons _ _ _ _ tail]
      simp [next,Bool.or_assoc]

theorem reject_run (w : Env) (bad : Bool) :
    run reject w [truth bad] =
      if bad then some (.returned 0,⟨3,1,1⟩)
      else some (.next w [],⟨1,0,1⟩) := by
  cases bad <;> rfl

structure Sized (p : Plan) : Prop where
  positive : 0 < p.readers
  space : 4 + p.readers ≤ p.slots
  fits : p.limit < 2^32
  shape : p.caps = [] ∨ p.caps.length = p.readers ∧ span p.caps ≤ p.limit

theorem input_run {p : Plan} (size : Sized p) (w : Env) :
    run (input p) w [] =
      if p.accepts w then some (.next (p.gateEnv w) [],Memory.inputTest p)
      else some (.returned 0,appendCost (Memory.inputTest p) Memory.ret) := by
  have fit : span p.caps < 2^32 := by
    rcases size.shape with empty | ⟨_,h⟩
    · rw [empty]; decide
    · exact Nat.lt_of_le_of_lt h size.fits
  have shape : p.caps = [] ∨ p.caps.length = (slots p).length := by
    simpa [slots] using size.shape.imp_right And.left
  let v := p.gateEnv w
  let ok := (v p.top).toNat ≤ p.limit
  have chk := tests_run _ _ v (!decide ok) fit shape
  rw [slots_lengths,p.lengths_gateEnv w size.space] at chk
  have bit : (!decide ok || !Caps.allows p.caps (p.lengths w)) = !decide (p.accepts w) := by
    simp [Plan.accepts,ok,v]
  rw [bit] at chk
  have first := seq (seq (longest_run p w size.space) (above_run v p.top p.limit size.fits [])) chk
  have stop := reject_run v (!decide (p.accepts w))
  by_cases ok : p.accepts w
  · rw [decide_eq_true ok] at first stop
    simp only [Bool.not_true,Bool.false_eq_true,ite_false] at first stop
    rw [input,seq first stop,ite_eq_left ok]
    by_cases one : p.readers ≤ 1 <;> by_cases uni : p.caps = [] <;>
      simp [combine,Memory.inputTest,Plan.overhead,Plan.inputStack,longestCost,testsCost,
        Plan.longestOps,one,List.length_eq_zero_iff,uni,v] <;> omega
  · rw [decide_eq_false ok] at first stop
    simp only [Bool.not_false,ite_true] at first stop
    rw [input,seq first stop,ite_eq_right ok]
    by_cases one : p.readers ≤ 1 <;> by_cases uni : p.caps = [] <;>
      simp [combine,Memory.inputTest,Memory.ret,appendCost,Plan.overhead,Plan.inputStack,
        longestCost,testsCost,Plan.longestOps,one,List.length_eq_zero_iff,uni] <;> omega

end Lorenz.Plugin.GateCode
