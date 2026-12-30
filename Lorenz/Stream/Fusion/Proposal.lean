import Lorenz.Stream.Fusion.Offer

/-!
# A proposed normalization and the evidence it requires

The caller still installs the original instruction graph. The proposed
combined block is used only to prove equality of offers. Recognition
can fail without affecting the source program or its budget.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)

inductive Layout where
  | words (reader : Nat) (before after : String)
  | rows (reader : Nat) (before after : String) (checked fields : List String)

structure Proposal where
  prior : Block
  valid : String
  guard : Expr
  layout : Layout
  test : Expr
  work : Block

namespace Proposal
variable (c : Proposal)

def rule : Rule :=
  match c.layout with
  | .words _ x y => ⟨c.valid,[x],[y],[],c.test,c.work⟩
  | .rows _ x y a b => ⟨c.valid,a,b,[x,y],c.test,c.work⟩

def stages (e : Expr) (m : Mode) : Block :=
  match c.layout with
  | .words i x y => c.rule.words e i x y m
  | .rows i x y .. => c.rule.rows e i m x y

def original : Block :=
  Rule.tail c.valid c.guard (c.prior.seq (c.stages c.test .check)) (c.stages c.test .process)

def combined (e : Expr) : Block :=
  Rule.tail c.valid c.guard c.prior (c.stages e .fused)

structure Witness (test e : Expr) : Prop where
  prior : c.prior.exits = false
  guard : c.rule.Guard c.guard
  consumer : c.rule.Public test
  evidence : c.rule.Evidence e

def check (test : Expr) : Check {e : Expr // c.Witness test e} := do
  if closed : c.prior.exits = false then
    let ⟨gate⟩ ← Identity.sameCondition [] c.guard (.var c.rule.valid)
    let ⟨pub⟩ ← independentTest c.rule.hidden test
    let ⟨e,ev⟩ ← c.rule.certify
    return ⟨e,closed,fun env => gate env env (by intro x y h; cases h; rfl),pub,ev⟩
  else failure

theorem checked {test e : Expr} (safe : Rule.RejectsZero test) (ok : c.Witness test e)
    (rs : Readers) (f : Frame) (live : f.stopped = false) :
    Rule.see test (exec rs c.original f) = Rule.see test (exec rs (c.combined e) f) := by
  have applyLaw {ι : Type} {advance : ι → ι} {read : ι → List Word} {n : Nat} {i : ι}
      (run : c.rule.Runs rs (c.stages e) advance read n i) :
      Rule.see test (exec rs c.original f) = Rule.see test (exec rs (c.combined e) f) := by
    have closed (m : Mode) : (c.stages e m).exits = false := by
      unfold stages
      split <;> rfl
    have same := run.terminal_eq safe ok.consumer ok.guard ok.prior closed live
    have eq : c.rule.valid = c.valid := by unfold rule; split <;> rfl
    have pre : c.stages e .check = c.stages c.test .check := by unfold stages; split <;> rfl
    have work : c.stages e .process = c.stages c.test .process := by unfold stages; split <;> rfl
    rw [eq,pre,work] at same
    exact same
  cases kind : c.layout with
  | words i x y =>
    have checked : c.rule.checked = [x] := by rw [rule,kind]
    have fields : c.rule.fields = [y] := by rw [rule,kind]
    have scan := ok.evidence.words rs i checked fields
    have eq : c.stages e = c.rule.words e i x y := by funext m; rw [stages,kind]
    rw [← eq] at scan
    exact applyLaw scan
  | rows i x y a b =>
    have offsets : c.rule.offsets = [x,y] := by rw [rule,kind]
    have scan := ok.evidence.rows i rs x y (by simp [offsets]) (by simp [offsets])
    have eq : c.stages e = fun m => c.rule.rows e i m x y := by funext m; rw [stages,kind]
    rw [← eq] at scan
    exact applyLaw scan

end Proposal
end Lorenz.Stream.Fusion
