import Lorenz.Debit
import Lorenz.Interface

/-!
# Step bounds paired with the exit that incurred them

Track only paths needed to check an explicit promise. Each alternative
contains a mark in the usual fact domain and a symbolic peak and net
debit. They account for potential in exactly the same way as `Funded`.
When sequencing two blocks, only the second block sees the first
block's result. Join the prices *after* evaluating the continuation.
-/

namespace Lorenz.Static
open Fact Store Named

structure StepBound where
  peak : Loan.Bound
  net : Loan.Bound

namespace StepBound

def eval (c : StepBound) (n : Nat) : Demand := ⟨c.peak.eval n, c.net.eval n⟩

def full (q : Loan.Bound) : StepBound := ⟨q,q⟩

def seq (x y : StepBound) : StepBound :=
  ⟨x.peak.choice (x.net.plus y.peak), x.net.plus y.net⟩

@[simp] theorem eval_seq (x y : StepBound) (n : Nat) :
    (x.seq y).eval n = (x.eval n).seq (y.eval n) := by
  simp only [eval, seq, Loan.Bound.eval_choice, Loan.Bound.eval_plus, Demand.seq,
    Demand.mk.injEq]
  omega

@[simp] theorem eval_full (q : Loan.Bound) (n : Nat) :
    (full q).eval n = .ofGate (q.eval n) 0 := by
  simp [full, eval, Demand.ofGate]

def dispatch (x : StepBound) := (full (.lit 1)).seq x

def imported (q : Loan.Bound) (ds : List Debit) (m : Mark) : StepBound :=
  match Debit.select ds m with
  | none => full q
  | some k => ⟨q,.lit k⟩

theorem imported_sound {before after : Nat} {u : Demand} {ds : List Debit}
    {out root : Tree} {m : Mark} (q : Loan.Bound) (n : Nat)
    (paid : Funded before after u (.ofGate (q.eval n) 0))
    (terms : Debit.Paid ds out before after u) (known : Holds root m out) :
    Funded before after u ((imported q ds m).eval n) := by
  unfold imported
  split
  · rwa [eval_full]
  · exact ⟨paid.1,Debit.select_sound terms known ‹_›⟩

end StepBound

structure PricedExit where
  mark : Mark
  steps : StepBound

namespace PricedExit

def after (prev next : PricedExit) : PricedExit :=
  ⟨next.mark,prev.steps.seq next.steps⟩

/-- Keep an explicit limit both on the number of surviving alternatives
and on the work done before a sequence of choices collapses again. -/
abbrev Query := Nat → Mark → Option (List PricedExit × Nat)

def leaf (f : Flow) (price : Mark → StepBound) : Query := fun fuel m =>
  let outcomes := f m
  if outcomes.length ≤ 128 ∧ outcomes.length < fuel then
    some (outcomes.map fun out => ⟨out,price out⟩,fuel - (outcomes.length + 1))
  else none

def map (q : Query) (f : Mark → PricedExit → PricedExit) : Query := fun fuel m =>
  (q fuel m).map fun (rows,left) => (rows.map (f m),left)

/-- A list limit shortcuts a wide split even with plenty of fuel left.
Omitting a possible exit would make a conditional guarantee unsound. -/
def combine (xs ys : List PricedExit) (left : Nat) : Option (List PricedExit × Nat) :=
  if xs.length + ys.length ≤ 128 then some (xs ++ ys,left) else none

def follow (q : Query) : List PricedExit → Nat → Option (List PricedExit × Nat)
  | [], fuel => some ([],fuel)
  | x::xs, fuel => do
    let (ys,more) ← q fuel x.mark
    let (zs,left) ← follow q xs more
    combine (ys.map x.after) zs left

def seq (a b : Query) : Query := fun fuel m => do
  let (xs,more) ← a fuel m
  follow b xs more

theorem follow_mem {q : Query} {xs result : List PricedExit} {fuel left : Nat}
    (ok : follow q xs fuel = some (result,left)) (x : PricedExit) (hx : x ∈ xs) :
    ∃ start ys stop, q start x.mark = some (ys,stop) ∧
      ∀ y ∈ ys, x.after y ∈ result := by
  induction xs generalizing fuel result left with
  | nil => contradiction
  | cons a rest ih =>
    simp only [follow, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨ys,more⟩,first,⟨zs,remaining⟩,later,joined⟩ := ok
    simp only [combine] at joined
    split at joined <;> try contradiction
    cases joined
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ⟨fuel,ys,more,first,fun y hy => List.mem_append_left _
        (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩
    · obtain ⟨s,ls,t,run,members⟩ := ih later mem
      exact ⟨s,ls,t,run,fun y hy => List.mem_append_right _ (members y hy)⟩

def branch (l r : Query) : Query
  | fuel, .inl x => l fuel x
  | fuel, .inr x => r fuel x
  | fuel, _ => do
    let (xs,more) ← l fuel .unknown
    let (ys,left) ← r more .unknown
    combine xs ys left

end PricedExit

/-- The size variable has the same scope as in `PriceBound.paid`.
There is a single witness for the return value and its charge. -/
structure StepAnalysis {α β : Type} (i : Account α) (j : Account β)
    (link : Providers → Prog Op α β) (growth : Nat → Nat) where
  run : PricedExit.Query
  sound : ∀ env a s n root m fuel rows left, i.size a + growth (i.size a) ≤ n →
    Holds root m (i.view a) → run fuel m = some (rows,left) →
    let r := (link env).run sem a s
    ∃ x ∈ rows, Holds root x.mark (j.view r.1) ∧
      Funded (i.phi a) (j.phi r.1) r.2.steps (x.steps.eval n)

end Lorenz.Static
