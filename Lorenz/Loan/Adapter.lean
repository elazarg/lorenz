import Lorenz.Loan.Pass
import Lorenz.Loan.Start
import Lorenz.Loan.Schedule

/-!
# Deploying an in-place pass on an immutable request

A loan normally overwrites its input. At the host boundary its target
becomes reader zero, and an equally large scratch region receives the
updated words. A checked edit can see earlier words only through its
registers. Thus the original target stays available throughout the pass.
-/
namespace Lorenz.Loan
open Scalar

/-- The witness identifies an existing checked definition, including
its public price. It need not inspect any caller-supplied words. -/
structure Pass (f : Func) where
  key : String
  edit : Edit
  shape : f.body = .loop (Each.loop key) edit.loan
  distinct : (("len(" ++ f.target ++ ")") :: f.params).Nodup
  arity : f.readers = []
  single : f.returnsWord = false
  mutable : f.readOnly = false

namespace Pass

private def recognize : (b : Block) →
    Option {p : String × Edit // b = .loop (Each.loop p.1) p.2.loan}
  | .loop ⟨.target, .each key false none⟩ body => do
    let ⟨e,h⟩ ← Edit.read? body
    return ⟨(key,e),congrArg (Block.loop (Each.loop key)) h.symm⟩
  | _ => none

def check (f : Func) : Except String (Pass f) := do
  if a : f.readers = [] then
    if r : f.returnsWord = false then
      if m : f.readOnly = false then
        if d : (("len(" ++ f.target ++ ")") :: f.params).Nodup then
          match recognize f.body with
          | some ⟨p,h⟩ => return ⟨p.1,p.2,h,d,a,r,m⟩
          | none => throw s!"'{f.name}' needs one forward mutable scan with only assignments and word conditions"
        else throw s!"duplicate plugin parameter in '{f.name}'"
      else throw s!"'{f.name}' needs a mutable array for plugin output"
    else throw s!"'{f.name}' cannot expose a loan return word as a plugin"
  else throw s!"'{f.name}' needs a single array to run as a plugin"

variable {f : Func} (p : Pass f)

/-- Each explicit emit reads the final item and writes one output word.
Retain the provider's published price, including any deliberate slack. -/
def provider : Stream.Func where
  name := f.name
  target := "$output"
  readers := [f.target]
  params := f.params
  returnsWord := false
  body := p.edit.pass p.key
  work := .structural _ _ _ {
    bill := f.quote.bill.plus (.mul (.lit 2) .size)
    valid := fun n => by
      rw [p.edit.pass_work, Bound.eval_plus, ← p.shape]
      exact Nat.add_le_add_right (f.quote.valid n) _
  }
  output := .structural _ _ _

theorem cost (n : Nat) : p.provider.cost n = f.cost n + 2*n := by
  exact Bound.eval_plus n f.quote.bill (.mul (.lit 2) .size)

theorem width (n : Nat) : p.provider.width n = n :=
  p.edit.pass_width p.key n

theorem run (xs args : List Word) :
    (p.provider.run [xs] args).1 = (f.run xs [] args).1 := by
  let s := f.initial xs [] args
  have h := Each.run (p.edit.visit p.key) s s.env 0 rfl rfl rfl
  have same : s.data.toList = xs := by simp [s, Func.initial]
  rw [same, ← p.shape] at h
  simp only [Func.run, (f.execute_refines xs [] args).1]
  refine Eq.trans ?_ h.symm
  let frame := Stream.Frame.start [f.target] f.params [xs] args
  have eq : s.env = frame.env := f.start_env xs args p.distinct
  rw [eq]
  exact p.edit.run p.key xs frame 0

theorem peak (xs args : List Word) :
    (p.provider.pass [xs] args).1.sink.high = xs.length := by
  have only : p.provider.body.appends = true := by
    simp [provider,Edit.pass,Edit.send,Stream.Block.appends,Edit.appends]
  rw [Stream.Func.peak_eq _ _ _ only, p.run, Func.length]

end Pass
end Lorenz.Loan
