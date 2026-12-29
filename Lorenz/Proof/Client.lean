import Lorenz.Proof.Source
import Lorenz.Output

/-!
# A certificate for a complete Lorenz client

The supplied texts and logical import names are part of the proposition.
A caller supplies the allowed grants and the exact expected header.
Separate the promises valid across all conforming procedure changes
from the delivery promise checked with the selected implementations.
-/
namespace Lorenz.Named
open Store

deriving instance DecidableEq for Claim

namespace Source

/-- Connect the provided texts to a parsed entry in the resolved graph.
The entry parser chooses the client kind. A pool's result type itself
depends on the resolved project. No filesystem lookup participates. -/
structure Program (src : Source) {P : Modules.Project → Type u}
    (parse : (root : Modules.Project) → Except String (P root)) where
  files : List Modules.SourceFile
  root : Modules.Project
  parsed : P root
  tokens : src.graph? = some files
  resolved : Modules.elaborate files = .ok root
  entry : root.path.toString = src.root
  compiled : parse root = .ok parsed

def program? (src : Source) {P : Modules.Project → Type u}
    (parse : (root : Modules.Project) → Except String (P root)) : Option (src.Program parse) :=
  match t : src.graph? with
  | none => none
  | some files =>
    match g : Modules.elaborate files with
    | .error _ => none
    | .ok root =>
      if e : root.path.toString = src.root then
        match h : parse root with
        | .error _ => none
        | .ok p => some ⟨files,root,p,t,g,e,h⟩
      else none

abbrev Client (src : Source) := src.Program parsePool

def client? (src : Source) : Option (Client src) := src.program? parsePool

/-- The typed program named by the source-level certificate is the same one
produced by compiling the entire graph in dependency order. -/
theorem Client.program {src : Source} (x : Client src) :
    compileGraph x.files = .ok x.parsed.block :=
  x.parsed.compiled x.resolved x.compiled

/-- A single boolean for kernel reduction. A false result can mean a
weaker contract, a different header, a parse error or an inconclusive
check. Use the executable for diagnostics. -/
def checkPool (src : Source) (limits : Spending) (c : Claim)
    (result : Verify.Observation := .any) : Bool :=
  match src.client? with
  | none => false
  | some x =>
    let p := x.parsed
    decide (p.claim = some c) &&
    (Grant.checkLimits p.pool.grants limits).toOption.isSome &&
    p.block.portableCheck c.budget &&
    coversSpending p.pool.fundedRanges c.spends &&
    p.block.provesAtQuote result &&
    (c.check p.block Evaluate.changes).toOption.isSome

/-- All the conclusions hold for the same client. The actual loaded
providers must meet the full header. The portable guarantee covers
admission, payment and the chosen observation for all replacements. -/
structure Guarantees {src : Source} (x : Client src) (limits : Spending) (c : Claim)
    (result : Verify.Observation := .any) : Prop where
  loaded : src.client? = some x
  header : x.parsed.claim = some c
  allowed : Grant.checkLimits x.parsed.pool.grants limits = .ok ()
  portable : ∀ (env : Static.Providers) (s : Nat), c.budget.cells ≤ s →
    Verify.Holds (x.parsed.block.link env) ⟨c.budget.steps,c.budget.frames,result,c.spends⟩ s
  linked : ∀ (s : Nat), c.budget.cells ≤ s → Verify.Holds x.parsed.block.code c.goal s

theorem checkPool_sound {src : Source} {limits : Spending} {c : Claim}
    {result : Verify.Observation} (accepted : src.checkPool limits c result = true) :
    ∃ x : Client src, Guarantees x limits c result := by
  simp only [checkPool] at accepted
  split at accepted <;> try contradiction
  rename_i x loaded
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨⟨⟨declared,allowed⟩,funded⟩,paid⟩,output⟩,linked⟩ := accepted
  refine ⟨x,loaded,declared,?_,x.parsed.funded_output _ funded paid output,?_⟩
  · cases e : Grant.checkLimits x.parsed.pool.grants limits with
    | error _ => simp [e, Except.toOption] at allowed
    | ok u => cases u; rfl
  · cases e : c.check x.parsed.block Evaluate.changes with
    | error _ => simp [e, Except.toOption] at linked
    | ok last => exact Verify.sweep_sound e

/-- Check a prediction for the least storage threshold. Predicting
`none` means no finite threshold guarantees this goal. Failure to build
a complete profile cannot validate either kind of prediction. -/
def checkMinimum (src : Source) (goal : Verify.Goal) (answer : Option Nat) : Bool :=
  match src.client? with
  | none => false
  | some x =>
    match Profile.table x.parsed.block.code 0 Evaluate.changes with
    | none => false
    | some rows => decide (Profile.required goal rows = answer)

theorem minimum_iff {src : Source} {x : Client src} (loaded : src.client? = some x)
    {goal : Verify.Goal} {answer : Option Nat} (ok : src.checkMinimum goal answer = true) (n : Nat) :
    (∃ k, answer = some k ∧ k ≤ n) ↔ ∀ s ≥ n, Verify.Holds x.parsed.block.code goal s := by
  simp only [checkMinimum, loaded] at ok
  split at ok <;> try contradiction
  rename_i rows complete
  rw [← of_decide_eq_true ok]
  exact x.parsed.require_iff ⟨rows,complete⟩ goal n

/-- A checked answer includes evidence that there is a parsed client,
even if no finite cell allowance can meet its goal. -/
theorem checkMinimum_sound {src : Source} {goal : Verify.Goal} {answer : Option Nat}
    (ok : src.checkMinimum goal answer = true) :
    ∃ x : Client src, src.client? = some x ∧ ∀ n,
      (∃ k, answer = some k ∧ k ≤ n) ↔ ∀ s ≥ n, Verify.Holds x.parsed.block.code goal s := by
  cases loaded : src.client? with
  | none => simp [checkMinimum,loaded] at ok
  | some x => exact ⟨x,rfl,minimum_iff loaded ok⟩

end Source
end Lorenz.Named
