import Lean.Elab.Deriving.ToExpr
import Lean.Elab.Tactic
import Lorenz.Wasm.Ceiling.Certificate

/-!
# Discharge instruction budgets with Lean arithmetic

The elaborator proposes a literal instruction list for fast symbolic
execution. The proof must replay the independent decoder on the bytes.
A wrong list, arithmetic hint or path expansion cannot certify a bill.
-/
namespace Lorenz.Wasm.Ceiling
open Lean Elab Tactic Meta

deriving instance ToExpr for Bin
deriving instance ToExpr for Op
deriving instance ToExpr for Entry

elab "wasm_entry " source:term:max : term => do
  let e ← whnf (← instantiateMVars (← Term.elabTermEnsuringType source (mkConst ``ByteArray)))
  let_expr ByteArray.mk a := e | throwError "expected literal module bytes"
  let_expr Array.mk _ xs := ← whnf a | throwError "expected an array"
  let mut rest := xs
  let mut bytes := ByteArray.empty
  repeat
    let t ← whnf rest
    if t.isAppOf ``List.nil then break
    let_expr List.cons _ x tail := t | throwError "expected a byte list"
    let .ok (.lit (.natVal v)) := Kernel.whnf (← getEnv) {} (mkApp (mkConst ``UInt8.toNat) x)
      | throwError "byte is not constant"
    bytes := bytes.push v.toUInt8
    rest := tail
  match decode bytes with
  | .error msg => throwError "{msg}"
  | .ok p => return toExpr p

/-- Reduce through instructions and labels. Stop at arithmetic claims,
    keeping the inputs and branch tests symbolic. -/
private partial def equations (e : Lean.Expr) : MetaM Lean.Expr := withIncRecDepth do
  let x ← whnf e
  if x.isAppOfArity ``And 2 then
    return mkApp2 (mkConst ``And) (← equations x.appFn!.appArg!) (← equations x.appArg!)
  if x.isForall then
    return ← withLocalDecl x.bindingName! .default x.bindingDomain! fun v => do
      mkForallFVars #[v] (← equations (x.bindingBody!.instantiate1 v))
  return x

elab "ceiling_paths" : tactic => liftMetaTactic1 fun g => g.withContext do
  return some (← g.change (← equations (← g.getType)))

/-- Put a constant increment on the left before simplifying comparisons.
Kernel reduction of `n + 4294967295` with symbolic `n` can otherwise
unfold a successor for every unit of a decrement. -/
theorem addFlip (x y : Word) : Bin.apply .add x y = some (y + x) := by
  simp [Bin.apply, BitVec.add_comm]

/-- Extract a contiguous field. In particular, clang splits n into
a multiple of the loop stride and a small tail. -/
theorem maskField (x k offset width : Nat)
    (low : k % 2^offset = 0) (high : k / 2^offset = 2^width - 1) :
    (x &&& k) = 2^offset * (x / 2^offset % 2^width) := by
  calc
    _ = _ := (Nat.mod_add_div (x &&& k) (2^offset)).symm
    _ = _ := by
      rw [Nat.and_mod_two_pow, low, Nat.and_zero, Nat.zero_add,
        Nat.and_div_two_pow, high, Nat.and_two_pow_sub_one_eq_mod]

simproc_decl reduceField ((_ &&& _ : Nat)) := fun e => do
  unless e.isAppOfArity ``HAnd.hAnd 6 do return .continue
  let some k ← getNatValue? e.appArg! | return .continue
  if k == 0 || k ≥ 2^32 then return .continue
  -- The lowest set bit gives the offset. The theorem checks both ends.
  let offset := (k &&& (2^32 - k)).log2
  let width := (k / 2^offset + 1).log2
  if k / 2^offset != 2^width - 1 then return .continue
  let pf := mkAppN (mkConst ``maskField) #[e.appFn!.appArg!, e.appArg!,
    toExpr offset, toExpr width, ← mkEqRefl (toExpr (0 : Nat)),
    ← mkEqRefl (toExpr (2^width - 1 : Nat))]
  let some (_,_,rhs) := (← inferType pf).eq? | return .continue
  return .done { expr := rhs, proof? := some pf }

private partial def separate (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    let (_,next) ← g.intro1P
    return ← separate next
  if t.isAppOfArity ``And 2 then
    return (← (← g.apply (mkConst ``And.intro)).mapM separate).flatten
  return [g]

elab "ceiling_cases" : tactic => liftMetaTactic separate

/-- Linear arithmetic can compare the two charges once it knows that
a full row remains when the cursor is strictly below the row count. -/
theorem scaledBound (n x : Nat) : n ≤ x ∨ n * x + n ≤ n * n := by
  by_cases done : n ≤ x
  · exact .inl done
  · have more : x + 1 ≤ n := by omega
    exact .inr (by simpa [Nat.mul_succ] using Nat.mul_le_mul_left n more)

elab "scale_counter" : tactic => liftMetaTactic1 fun g => g.withContext do
  let some t := (← instantiateMVars (← g.getType)).find? fun x =>
    x.isAppOfArity ``HMul.hMul 6 && x.appArg!.isAppOf ``BitVec.toNat &&
    x.appFn!.appArg!.hasFVar && !x.hasLooseBVars
    | return some g
  let pf ← mkAppM ``scaledBound #[t.appFn!.appArg!, t.appArg!]
  return some (← (← g.assert `bound (← inferType pf) pf).intro1P).2

macro "pay_paths" : tactic =>
  `(tactic| (
    ceiling_paths
    all_goals simp (config := { failIfUnchanged := false }) only [addFlip] at *
    all_goals simp (config := { failIfUnchanged := false }) [store,Bin.apply,truth,initial] at *
    all_goals simp (config := { failIfUnchanged := false }) only
      [BitVec.lt_def,BitVec.le_def,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,
       BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
       BitVec.toNat_and,reduceField,Nat.div_one,Nat.one_mul,
       BitVec.toNat_udiv,BitVec.toNat_mul,BitVec.toNat_shiftLeft,
       apply_ite BitVec.toNat, Nat.reduceMod, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul] at *
    all_goals ceiling_cases
    all_goals first
      | omega
      | split <;> omega
      | (simp (config := { failIfUnchanged := false }) (disch := omega) only
          [Nat.mod_eq_of_lt, Nat.mul_add, Nat.mul_one, Nat.mul_zero] at *
         scale_counter
         omega)))

theorem closedEmpty (P : Point → Prop) : (∀ p ∈ ([] : Map), P p) ↔ True := by simp

macro "pay_cuts " ps:ident : tactic =>
  `(tactic| (
    unfold $ps
    simp only [Closed,List.forall_mem_cons,closedEmpty,and_true]
    repeat' apply And.intro
    all_goals
      as_aux_lemma =>
        intro e hyp
        pay_paths))

macro "cover_paths " ps:ident " depth " d:num : tactic =>
  `(tactic| (
    apply covers (ps := $ps) (bound := $d)
    · pay_cuts $ps
    · as_aux_lemma =>
        intro n args small count
        pay_paths))

macro "price_paths " ps:ident " with " price:ident " depth " d:num : tactic =>
  `(tactic| (
    apply coversBy (ps := $ps) (bound := $d) (price := $price)
    · intro length valid
      pay_cuts $ps
    · as_aux_lemma =>
        intro n args small count
        unfold $price
        pay_paths))

end Lorenz.Wasm.Ceiling
