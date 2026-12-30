import Lorenz.Stream.Identity
import Lorenz.Stream.Fusion.Cursors
import Lorenz.Stream.Preserve

/-!
# Which locals can cross a validation scan?

Discard the old field and offset slots on return. Before running the
processor, bring its freshly loaded fields back into the relation.
The usual block comparison checks each read and write with the private
slots hidden. The enclosing cursor stack is independent on each side.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Loan.Alpha

def Agree (hidden : List String) (l r : Env) := ∀ x, x ∉ hidden → l x = r x

private def mask (hidden : List String) : Names := ("","") :: hidden.map (·,"")

private theorem sound {xs : List String} {x y : String} (mark : "" ∉ xs)
    (ref : Ref (mask xs) x y) : x = y ∧ x ∉ xs := by
  cases ref with
  | here => exact ⟨rfl,mark⟩
  | tail _ right ref =>
    clear mark
    induction xs with
    | nil => cases ref; simp
    | cons a xs ih =>
      cases ref with
      | here => contradiction
      | tail l _ prev =>
        obtain ⟨eq,out⟩ := ih prev
        exact ⟨eq,by simp [l,out]⟩

private theorem visible {xs : List String} {x : String} (out : x ∉ xs) :
    Ref (mask xs) x x := by
  by_cases eq : x = ""
  · subst x; exact .here
  apply Ref.tail eq eq
  induction xs with
  | nil => exact .free
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at out
    exact .tail out.1 eq (ih out.2)

def Isolated (hidden : List String) (b : Block) : Prop :=
  ∀ rs f g, f.stopped = g.stopped → f.sink = g.sink → Agree hidden f.env g.env →
    let l := exec rs b f
    let r := exec rs b g
    l.sink = r.sink ∧ Agree hidden l.env r.env ∧ l.cursors = f.cursors

def isolated (hidden : List String) (b : Block) : Check (PLift (Isolated hidden b)) := do
  if mark : "" ∉ hidden then
    let ⟨ind⟩ ← independent b
    let ⟨same⟩ ← Identity.respects (mask hidden) b
    return ⟨by
      intro rs f g live sink inSync
      let h := {g with cursors := f.cursors}
      have rel : Identity.Related (mask hidden) f h := by
        refine ⟨?_,sink,rfl,live⟩
        intro i j ref
        obtain ⟨rfl,out⟩ := sound mark ref
        exact inSync _ out
      have after : Identity.Related (mask hidden) (exec rs b f) (exec rs b h) :=
        same rs f h rel
      unfold h at after
      rw [ind.change rs g f.cursors] at after
      exact ⟨after.sink,fun _ out => after.env _ _ (visible out),ind.cursors rs f⟩⟩
  else failure

/-- Probe writes are left to right and a short probe sequence can
leave a private prefix. -/
def loadFields : Frame → List String → List Word → Frame
  | f, k :: ks, v :: vs => loadFields (f.write k v) ks vs
  | f, _, _ => f

variable (f : Frame) (keys : List String) (vs : List Word)

theorem loadFacts :
    (loadFields f keys vs).sink = f.sink ∧ (loadFields f keys vs).cursors = f.cursors ∧
      (loadFields f keys vs).stopped = f.stopped := by
  induction keys generalizing f vs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x ks ih =>
    cases vs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons v vs => exact ih (f.write x v) vs

theorem loadOther {k : String} (absent : k ∉ keys) :
    (loadFields f keys vs).env k = f.env k := by
  induction keys generalizing f vs with
  | nil => rfl
  | cons x ks ih =>
    simp only [List.mem_cons,not_or] at absent
    cases vs with
    | nil => rfl
    | cons v vs => rw [loadFields,ih _ _ absent.2,Frame.env_write,ite_eq_right absent.1]

theorem loadSame {k : String} (present : k ∈ keys) (count : vs.length = keys.length) (g : Frame) :
    (loadFields f keys vs).env k = (loadFields g keys vs).env k := by
  induction keys generalizing f g vs with
  | nil => contradiction
  | cons x ks ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      by_cases more : k ∈ ks
      · exact ih _ _ more (Nat.succ.inj count) _
      · have first : k = x := (List.mem_cons.mp present).resolve_right more
        rw [loadFields,loadFields,loadOther _ _ _ more,loadOther _ _ _ more]
        simp [Frame.env_write,first]

/-- Apply the same hidden-slot test to the client's final condition. -/
def independentTest (hidden : List String) (test : Expr) : Check (PLift
    (∀ l r, Agree hidden l r → (test.eval l != 0) = (test.eval r != 0))) := do
  if mark : "" ∉ hidden then
    let ⟨same⟩ ← Identity.sameCondition (mask hidden) test test
    return ⟨by
      intro l r sync
      apply same
      intro i j ref
      obtain ⟨rfl,out⟩ := sound mark ref
      exact sync i out⟩
  else failure

end Lorenz.Stream.Fusion
