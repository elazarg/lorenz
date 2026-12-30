import Lorenz.Proof

/-!
# Exposing a parsed stream block to Lean's simplifier

A closed stream body may reduce only after checking an entire source graph.
Reduce the selected fragment once and check a separate closed equation with
`kernel_rfl`. The generated term is a proposed witness. It supplies
no proof of its own. This helper handles first-order constructors and
literals, including names built by the parser from bytes.
-/
namespace Lorenz.Proof
open Lean Elab Term Meta

private def literalNat (e : Expr) : TermElabM Nat := do
  let .ok (.lit (.natVal n)) := Kernel.whnf (← getEnv) {} e | throwError "expected a literal"
  return n

private partial def closedData (e : Expr) : TermElabM Expr := withIncRecDepth do
  let .ok a := Kernel.whnf (← getEnv) {} e | throwError "expected a closed expression"
  if a.isLit then return a
  if a.isAppOf ``String.ofByteArray then
    let bytes := a.getAppArgs[0]!
    let n ← literalNat (mkApp (mkConst ``ByteArray.size) bytes)
    let mut data := ByteArray.empty
    for i in [:n] do
      let b := mkApp2 (mkConst ``ByteArray.get!) bytes (mkRawNatLit i)
      data := data.push (← literalNat (mkApp (mkConst ``UInt8.toNat) b)).toUInt8
    let some s := String.fromUTF8? data | throwError "invalid name"
    return toExpr s
  if a.isAppOf ``BitVec.ofFin then
    let width ← literalNat a.getAppArgs[0]!
    let n ← literalNat (← mkAppM ``BitVec.toNat #[a])
    return toExpr (BitVec.ofNat width n)
  unless ← isConstructorApp a do throwError "unsupported stream term {a.getAppFn}"
  return mkAppN a.getAppFn (← a.getAppArgs.mapM closedData)

elab "kernel_block " arg:term:max : term => do
  let e ← elabTermEnsuringType arg (mkConst ``Stream.Block)
  closedData (← instantiateMVars e)

end Lorenz.Proof
