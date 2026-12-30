import Lorenz.Loan.Measured.Init

/-!
# Preserve an unchanged return across the full-buffer interface

A branch that declines a reservation can still return its input.
The copy is part of the transport. It does not run a source loan.
-/
namespace Lorenz.Owner
open Scalar Stream.Fold Loan.Measured

def copyInput : Stream.Block :=
  .scan (.each 0 (slot "")) (.step (.emit (.var (slot ""))))

private theorem copy_one (xs : List Word) (s : Stream.Frame) (k : String) (free : k ≠ slot "") :
    let t := exec [xs] copyInput s
    t.env k = s.env k ∧ t.output = xs.reverse ++ s.output := by
  let step : Registers → Word → Registers := fun a x => (a.1,x::a.2)
  have one : Implements [xs] (slot "") (.step (.emit (.var (slot ""))))
      (register k) step := by
    intro f x n
    simp only [Stream.Block.code, Prog.run, Stream.sem, Stream.Act.apply, observe,
      output_push, env_mk, register, step, Expr.eval, Expr.run,
      Stream.Frame.env_write, output_write, ite_eq_right free, ite_true]
    exact ⟨trivial,rfl⟩
  have many (ys : List Word) (a : Registers) :
      ys.foldl step a = (a.1, ys.reverse ++ a.2) := by
    induction ys generalizing a <;> simp_all [step]
  have h := scanned one rfl 0 s 0
  rw [show Stream.readAt [xs] 0 = xs from rfl, many] at h
  exact Prod.mk.inj h

/-- The copy loop can change only its binder. Other measured loan
registers, including the tally, are available to the receipt. -/
theorem copy_env (xs : List Word) (s : Stream.Frame) (k : String) (free : k ≠ slot "") :
    (exec [xs] copyInput s).env k = s.env k :=
  (copy_one xs s k free).1

theorem copy_exec (xs : List Word) (s : Stream.Frame) (live : s.stopped = false) :
    let t := exec [xs] copyInput s
    t.output.reverse = s.output.reverse ++ xs ∧
      (∀ k, safeName k → t.env k = s.env k) ∧ t.stopped = false := by
  refine ⟨?_, fun k h => copy_env xs s k (safeName_ne_slot h ""),
    copyInput.running_of_no_exit [xs] s 0 live rfl⟩
  rw [(copy_one xs s "" (by decide)).2, List.reverse_append,List.reverse_reverse]

end Lorenz.Owner
