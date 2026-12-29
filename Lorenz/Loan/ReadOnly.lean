import Lorenz.Loan.Schedule

/-!
# Loans that preserve the target

A loan can update its registers, run a partition query and return a word
while preserving every element of the target. Check both branches and
all resolved callees, including calls on a shorter prefix. Mutable target
element loops write back on every visit, even on an early exit. Read-only
element loops can inspect the target without writing to it.
-/

namespace Lorenz.Loan
namespace Block

variable {len : Nat}

private theorem advance (s : State len) (l : Loop) (ok : noWriteback l = true) :
    (s.advance l).data = s.data := by
  cases hs : l.src <;> cases hm : l.mode <;>
    simp only [noWriteback, State.advance, hs, hm] at ok ⊢
  all_goals first | contradiction | split <;> rfl

private theorem visit (s : State len) (l : Loop) :
    (s.visit l).elim (fun t => t.data = s.data) (fun t => t.data = s.data) := by
  cases hm : l.mode <;> simp only [State.visit, hm] <;>
    split <;> (try split) <;> rfl

private theorem repeatVisit (p : Program len)
    (step : ∀ s k, (p.run sem s k).1.data = s.data) (count : Nat) (s : State len) (k : Nat) :
    (Prog.iter (p.run sem) count s k).1.data = s.data := by
  induction count generalizing s k with
  | zero => rfl
  | succ n ih => exact (ih _ _).trans (step s k)

/-- The check applies to any initial state and any loop bound, independently
of index validation or the construction of a source function. -/
theorem readOnly_compile (p : Block) (h : p.readOnly = true) (n : Nat) (s : State len) (k : Nat) :
    ((p.compile len n).run sem s k).1.data = s.data := by
  induction p generalizing s k with
  | skip => rfl
  | act a => cases a <;> first | rfl | contradiction
  | seq x y hx hy =>
    simp only [readOnly, Bool.and_eq_true] at h
    simp only [compile, compileFor, Prog.run, Prog.thenRun, sem]
    split
    · exact (hy h.2 _ _).trans (hx h.1 s k)
    · exact hx h.1 s k
  | branch t x y hx hy =>
    simp only [readOnly, Bool.and_eq_true] at h
    cases t <;> simp only [compile, compileFor, Prog.run, Prog.thenRun, sem, State.test] <;> split
    all_goals first | exact hx h.1 _ _ | exact hy h.2 _ _
  | partition q => rw [partition_run]; rfl
  | loop l body ih =>
    simp only [readOnly, Bool.and_eq_true] at h
    let one : Program len := .seq (.prim (.visit l))
      (.branch (.seq (body.compile len n) (.prim (.advance l))) .skip)
    have step (a : State len) (b : Nat) : (one.run sem a b).1.data = a.data := by
      have same := visit a l
      simp only [one, Prog.run, Prog.thenRun, sem]
      cases eq : a.visit l <;> rw [eq] at same
      · exact (advance _ l h.1).trans ((ih h.2 _ _).trans same)
      · exact same
    exact repeatVisit one step (l.limit.eval n) (s.startLoop l).1
      ((Usage.tick l.setup).cells.remaining k)
  | inlineCall c body ih =>
    have same := ih h (s.enter c).1 ((Usage.tick (c.args.cost + 1)).cells.remaining k)
    simp only [compile, compileFor, Prog.run, Prog.thenRun, sem, State.leave]
    split <;> exact same

end Block

theorem Func.readOnly_run (f : Func) (h : f.body.readOnly = true) (buf readers args) :
    (f.run buf readers args).1 = buf := by
  simp only [Func.run, (f.execute_refines buf readers args).1, f.body.readOnly_compile h]
  simp [Func.initial]

end Lorenz.Loan
