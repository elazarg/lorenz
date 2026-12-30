import Lorenz.Proof.Open
import Lorenz.Proof.Dispatch
import Lorenz.Proof.Reduce
import Lean.Elab.Term
import Lean.Elab.Tactic.Rewrite
import Lean.Elab.Command
import Lean.Elab.Deriving.ToExpr

namespace Lorenz.Proof
open Lean Meta Elab Term

private def kind : Static.Kind → TermElabM (TSyntax `term)
  | .unit => `(Static.Kind.unit)
  | .word => `(Static.Kind.word)
  | .buffer => `(Static.Kind.buffer)
  | .pending => `(Static.Kind.pending)
  | .saved => `(Static.Kind.saved)
  | .quota tag => `(Static.Kind.quota $(quote tag))
  | .writer => `(Static.Kind.writer)
  | .sum a b => do `(Static.Kind.sum $(← kind a) $(← kind b))
  | .pair a b => do `(Static.Kind.pair $(← kind a) $(← kind b))
  | .sealed k a => do `(Static.Kind.sealed $(quote k) $(← kind a))

private def fields (xs : Named.Fields) : TermElabM (TSyntax `term) := do
  let fs ← xs.toArray.mapM fun (k, a) => do `(($(quote k), $(← kind a)))
  `([$[$fs],*])

private def literal (e : Expr) : TermElabM String := do
  let .lit (.strVal s) ← whnf e | throwError "expected a source string or include_str"
  return s

private partial def sourceFiles (e : Expr) : TermElabM (List (String × String)) := withIncRecDepth do
  let v ← whnf e
  if v.isAppOf ``List.nil then return []
  unless v.isAppOf ``List.cons do throwError "expected a list of Lorenz source files"
  let pair ← whnf v.appFn!.appArg!
  unless pair.isAppOf ``Prod.mk do throwError "expected a filename and source string"
  let path ← literal pair.appFn!.appArg!
  let body ← literal pair.appArg!
  return (path, body) :: (← sourceFiles v.appArg!)

/-- Read the proposed source graph only to infer the layout. The kernel
repeats module resolution when it checks the resulting export. -/
private def readSource (src : Expr) : TermElabM Named.Source := do
  let v ← whnf src
  unless v.isAppOf ``Named.Source.mk do throwError "expected a closed Lorenz source graph"
  return ⟨← literal v.appFn!.appArg!, ← sourceFiles v.appArg!⟩

/-- Import one public procedure from a Lorenz library or source graph. -/
elab "vproc " key:str " from " src:term : term => do
  let source ← readSource (← elabTermEnsuringType src (mkConst ``Named.Source))
  let some p := source.procedure key.getString
    | throwErrorAt key "expected an exported procedure of a checked Lorenz library"
  let t ← `(Named.Export.mk (source := $src) (key := $key)
    (params := $(← fields p.params)) (results := $(← fields p.results))
    (by decide +kernel) (by decide +kernel))
  elabTerm t none

deriving instance ToExpr for Fact.Dir
deriving instance ToExpr for Fact.Term
deriving instance ToExpr for Fact.Direction
deriving instance ToExpr for Fact.Guard
deriving instance ToExpr for Fact.Bound
deriving instance ToExpr for Fact.Clause

/-- A closed equation for the public postconditions. The list proposed
by the elaborator must be definitionally equal to the actual clauses
of the checked export, including order, labels, paths and guards. -/
elab "lorenz_clauses " f:term:max : term => do
  let obj ← instantiateMVars (← elabTerm f none)
  let args ← exportArgs obj
  let source ← readSource args[0]!
  let name ← literal args[1]!
  let some procedure := source.procedure name
    | throwErrorAt f "expected an exported procedure of a checked Lorenz library"
  let lhs ← mkAppM ``Named.Signature.clauses #[← mkAppM ``Named.Export.api #[obj]]
  let rhs := toExpr procedure.clauses
  let statement ← mkEq lhs rhs
  let proof ← mkEqRefl rhs
  let decl ← withOptions (Elab.async.set · false) do mkAuxLemma [] statement proof
  return mkConst decl

private def readExports (gs : Option (Array (TSyntax `term))) : TermElabM (Option (Array Expr)) :=
  gs.mapM fun args => args.mapM fun g => do instantiateMVars (← elabTerm g none)

/-- Inspect the checked case equation with the original Lorenz parameter names. -/
syntax "#lorenz_cases " term (" using " "[" term,* "]")? : command
elab_rules : command
| `(#lorenz_cases $f $[using [$gs,*]]?) => Command.liftTermElabM do
  let proc ← instantiateMVars (← elabTerm f none)
  let eq ← caseLemma proc (← readExports (gs.map (·.getElems)))
  logInfo m!"{← inferType eq}"

/-- Replace a concrete case obligation with the checked equation.
Use after applying the export's `certify` theorem and introducing its inputs. -/
syntax "lorenz_cases" (" using " "[" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| lorenz_cases $[using [$gs,*]]?) => Tactic.withMainContext do
  let goal ← Tactic.getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let imports ← readExports (gs.map (·.getElems))
  let proc ← if imports.isSome then do
      unless target.isAppOfArity ``Named.OpenBody.casesOf 7 &&
          target.getAppArgs[2]!.isAppOfArity ``Named.Export.body 5 do
        throwError "expected a linked case goal after applying certifyLinked and introducing the inputs"
      pure target.getAppArgs[2]!.appArg!
    else do
      unless target.isAppOfArity ``Named.Export.casesOf 8 do
        throwError "expected an Export.casesOf goal after applying the export's certify theorem and introducing the inputs"
      pure target.getAppArgs[4]!
  let eq ← caseLemma proc imports
  let r ← goal.rewrite target eq (config := { transparency := .default })
  Tactic.replaceMainGoal ((← goal.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)

/- Submit a closed, optionally quantified equation directly to the kernel.
The proof term is reflexivity under the equation's binders. -/
open Lean.Elab.Tactic in
elab "kernel_rfl" : tactic => do
  closeMainGoalUsing `kernel_rfl fun ty _ => do
    let ty ← instantiateMVars ty
    if ty.hasFVar || ty.hasMVar then throwError "expected a closed equation"
    let pf ← forallTelescope ty fun xs body => do
      let some (_, _, rhs) := body.eq? | throwError "expected a closed equation"
      mkLambdaFVars xs (← mkEqRefl rhs)
    let lemmaName ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty pf
    return mkConst lemmaName

/- Check a group of closed equations in one kernel reduction. The
shared computation often includes loading and checking a whole program.
The projections recover the individual proofs by product injectivity. -/
open Lean.Elab.Tactic in
elab "kernel_rfls" : tactic => withMainContext do
  let last :: rest := (← getUnsolvedGoals).reverse | throwNoGoalsToBeSolved
  let equation (g : MVarId) : TacticM (Expr × Expr) := do
    let ty ← instantiateMVars (← g.getType)
    let some (_,lhs,rhs) := ty.eq? | throwError "expected closed equations"
    if ty.hasFVar || ty.hasMVar then throwError "expected closed equations"
    return (lhs,rhs)
  let (first,second) ← equation last
  let mut lhs := first
  let mut rhs := second
  for g in rest do
    let (x,y) ← equation g
    lhs ← mkAppM ``Prod.mk #[x,lhs]
    rhs ← mkAppM ``Prod.mk #[y,rhs]
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs)
  let mut eq := Lean.mkConst name
  for g in rest.reverse do
    let sides ← mkAppM ``Prod.mk.inj #[eq]
    g.assign (← mkAppM ``And.left #[sides])
    eq ← mkAppM ``And.right #[sides]
  last.assign eq
  setGoals []

end Lorenz.Proof
