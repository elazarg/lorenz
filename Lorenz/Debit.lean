import Lorenz.Post.Path
import Lorenz.Loan.Compare

/-!
# A step debit conditional on an exit

The amount includes dispatch. It bounds the signed net step demand
adjusted by the change in potential carried by the arguments. A caller
still has to fund the peak before learning which exit it receives.
-/

namespace Lorenz.Named
open Fact

structure Debit where
  path : Path
  label : String
  limit : Nat
  deriving Repr, DecidableEq

namespace Debit

def describe (d : Debit) : String := s!"on {d.label} debit <= {d.limit}"

def Paid (ds : List Debit) (output : Tree) (before after : Nat) (steps : Demand) : Prop :=
  ∀ d ∈ ds, (locate output d.path).isSome = true →
    steps.net + after ≤ (before : Int) + d.limit

def covers (impl spec : List Debit) : Bool :=
  spec.all fun d => impl.any fun e =>
    decide (e.path = d.path ∧ e.label = d.label ∧ e.limit ≤ d.limit)

theorem covers_refl (ds : List Debit) : covers ds ds = true :=
  List.all_eq_true.mpr fun d mem =>
    List.any_eq_true.mpr ⟨d,mem,decide_eq_true ⟨rfl,rfl,Nat.le_refl _⟩⟩

theorem Paid.weaken {a b : List Debit} {out : Tree} {x y : Nat} {u : Demand}
    (paid : Paid a out x y u) (ok : covers a b = true) : Paid b out x y u := by
  intro d mem yes
  obtain ⟨e,member,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok d mem)
  obtain ⟨path,_,le⟩ := of_decide_eq_true same
  have := paid e member (by rw [path]; exact yes)
  omega

/-- A provider must justify its promise unless the path is impossible.
A caller may rely on it only for a definitely present path. -/
def check (d : Debit) (m : Mark) (net : Loan.Bound) : Bool :=
  Post.absent (Post.inspect m d.path) || net.fits (.lit d.limit)

theorem check_sound {d : Debit} {m : Mark} {root out : Tree} {net : Loan.Bound}
    (proof : check d m net = true) (known : Holds root m out)
    (yes : (locate out d.path).isSome = true) (n : Nat) : net.eval n ≤ d.limit := by
  rcases Bool.or_eq_true_iff.mp proof with absent | fits
  · rw [Post.absent_sound known absent] at yes
    contradiction
  · exact Loan.Bound.fits_sound fits n

def select (ds : List Debit) (m : Mark) : Option Nat :=
  ds.foldr (fun d rest =>
    if Post.present (Post.inspect m d.path) then
      some (min d.limit (rest.getD d.limit))
    else rest) none

theorem select_sound {ds : List Debit} {m : Mark} {root out : Tree}
    {before after : Nat} {steps : Demand} (paid : Paid ds out before after steps)
    (known : Holds root m out) {k : Nat} (got : select ds m = some k) :
    steps.net + after ≤ (before : Int) + k := by
  induction ds generalizing k with
  | nil => contradiction
  | cons d ds ih =>
    have tail : Paid ds out before after steps := fun e h => paid e (List.mem_cons_of_mem _ h)
    change (if Post.present (Post.inspect m d.path) then
      some (min d.limit ((select ds m).getD d.limit)) else select ds m) = some k at got
    split at got
    · rename_i present
      have current := paid d (by simp) (Post.present_sound known present)
      cases eq : select ds m with
      | none => simp [eq] at got; omega
      | some v =>
        have := ih tail eq
        simp [eq] at got
        omega
    · exact ih tail got

end Debit
end Lorenz.Named
