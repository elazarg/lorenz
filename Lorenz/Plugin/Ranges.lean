import Lorenz.Plugin.Countdown
import Lorenz.Plugin.Meter

/-!
# Unsigned local bounds at loop entry

The meter can use any proven domain for the incoming locals. Propagate
assignments through sequences. At a join or a loop, forget every slot that
can be written. This pass only affects instruction bounds.
-/
namespace Lorenz.Plugin
open Wasm

namespace Ranges

/-- Facts that survive any number of executions, including a stopped one. -/
def stable (ρ : Domain) (p : Code) : Domain :=
  fun i => if Countdown.keeps i p then ρ i else .any

theorem stable_models {s : State} {ρ : Domain} (given : ρ.Models s.env) (p : Code) :
    (stable ρ p).Models s.env := by
  intro i
  unfold stable
  split
  · exact given _
  · exact Range.any_ok _

private theorem unchanged {s t : State} {ρ : Domain} {p : Code}
    (given : (stable ρ p).Models s.env)
    (same : ∀ i, Countdown.keeps i p = true → t.env i = s.env i) :
    (stable ρ p).Models t.env := by
  intro i
  by_cases h : Countdown.keeps i p = true
  · rw [same i h]
    exact given i
  · simp only [stable,h, Bool.false_eq_true, ite_false]
    exact Range.any_ok _

theorem advanced {t : Traversal} {b : Code} {ρ : Domain}
    {s u : State} {rest tail : Tails} {n : Nat}
    (given : (stable ρ (.loop t b)).Models s.env)
    (step : t.advance rest s n = some (tail,u)) :
    (stable ρ (.loop t b)).Models u.env :=
  unchanged given fun _ h => Countdown.unbound_ok (Bool.and_eq_true_iff.mp h).1 step

theorem survives {t : Traversal} {b : Code} {ρ : Domain} {rs : Stream.Readers}
    {u v : State} (given : (stable ρ (.loop t b)).Models u.env) (body : b.eval rs u = some v) :
    (stable ρ (.loop t b)).Models v.env :=
  unchanged given fun _ h => Countdown.keeps_ok (Bool.and_eq_true_iff.mp h).2 body

theorem stable_eval {rs : Stream.Readers} {p : Code} {s t : State} {ρ : Domain}
    (given : ρ.Models s.env) (run : p.eval rs s = some t) :
    (stable ρ p).Models t.env :=
  unchanged (stable_models given p) fun _ h => Countdown.keeps_ok h run

end Ranges

/-- Only the countdown's private cursor can reduce the initial fuel. -/
def Traversal.boundedTrips (t : Traversal) (len : Nat → Nat) (ρ : Domain) : Nat :=
  match t with
  | .down n i => min n (ρ i).hi
  | _ => t.trips len

theorem Traversal.fuel_bounded (t : Traversal) {rs : Stream.Readers} {s : State}
    {len : Nat → Nat} {ρ : Domain} (le : ∀ i, (Stream.readAt rs i).length ≤ len i)
    (given : ρ.Models s.env) : t.fuel rs s ≤ t.boundedTrips len ρ := by
  cases t with
  | down n i =>
    exact Nat.le_min.mpr ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) (given i).2⟩
  | _ => exact Nat.le_trans (Traversal.fuel_le ..) (Traversal.visits_le _ rs len le)

end Lorenz.Plugin
