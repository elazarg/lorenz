import Lorenz.Plugin.Lookup.Entry
import Lorenz.Plugin.Lookup.Laws
import Lorenz.Plugin.Delivery.Meter

/-! Exact work between the first producer and its consumer.

The shape test costs ten guest visits. Two return immediately on
malformed records. Otherwise initializing the cursor, entering both
labels and testing for the end add eight. A successful row through the
next end test costs 31. An unfunded split stops after five, a missing
value after 23, and an interrupted import after 19. Only an iteration
enters the additional conditional inside the loop. -/
namespace Lorenz.Plugin.Lookup
open Wasm (Cost Word)

def Scan.steps (r : Scan α) : Nat :=
  let paid := 4 * r.queries.length
  match r.result with
  | .done _ => 1 + paid
  | .stop .malformed => 1
  | .stop .exhausted => 2 + paid
  | .stop .missing | .stop .abort => 1 + paid - 1

def Scan.charge (r : Scan α) : Cost :=
  let count := r.queries.length
  match r.result with
  | .done _ => ⟨18 + 31 * count,3,if count = 0 then 2 else 3⟩
  | .stop .malformed => ⟨12,3,1⟩
  | .stop .exhausted => ⟨18 + 31 * count + 5,3,3⟩
  | .stop .missing => ⟨18 + 31 * count - 8,3,3⟩
  | .stop .abort => ⟨18 + 31 * count - 12,3,3⟩

def Spec.ceiling (s : Spec) : Cost := ⟨18 + 31 * s.limit,3,3⟩

def Spec.meter (s : Spec) (ports : Ports) (cost : Cost) : Cost :=
  appendCost s.ceiling (ports.meter cost)

theorem Spec.meter_mono (s : Spec) (ports : Ports) {a b : Cost} (h : a.Le b) :
    (s.meter ports a).Le (s.meter ports b) := by
  have next := ports.meter_mono h
  simp only [meter,appendCost,Cost.Le] at *
  omega

variable (s : Spec) (host : Host) (xs : List Word) (calls : Nat)

theorem steps_le : (fill s host xs calls).steps ≤ s.reserve := by
  have h := fill_bounded s host xs calls
  have e := @fill_exhausted_lt s host xs calls
  simp only [Scan.steps,Spec.reserve]
  split <;> first | omega | (have := e (by assumption); omega)

theorem charge_le : (fill s host xs calls).charge.Le s.ceiling := by
  have h := fill_bounded s host xs calls
  have e := @fill_exhausted_lt s host xs calls
  simp only [Scan.charge,Spec.ceiling]
  split <;> simp [Cost.Le] <;> first | omega | (split <;> omega) | (have := e (by assumption); omega)

/-- A smaller request can contain fewer complete records than the
deployed guest accepts. Specialize the ceiling without changing its code. -/
def Spec.atWidth (spec : Spec) (width : Nat) : Spec :=
  { spec with limit := min spec.limit (width / spec.stride)
              bounded := Nat.le_trans (Nat.min_le_left ..) spec.bounded }

def Spec.forRequest (spec : Spec) (c : Pipeline) (ns : List Nat) (priced : List Word) :=
  spec.atWidth (c.first.handoffWidth (ns.take c.cut) priced)

private theorem rows_at (width n : Nat) :
    rows (s.atWidth width) host n xs calls = rows s host n xs calls := by
  induction n generalizing xs calls with
  | zero => rfl
  | succ n ih =>
    cases calls with
    | zero => rfl
    | succ k =>
      rw [rows,rows,ih]
      rfl

theorem fill_at {ys : List Word} {width : Nat} (h : ys.length ≤ width) :
    fill (s.atWidth width) host ys calls = fill s host ys calls := by
  have valid : (s.atWidth width).valid ys.length ↔ s.valid ys.length := by
    simp only [Spec.valid,Spec.atWidth,Nat.le_min, Nat.div_le_div_right h, and_true]
  simp only [fill,valid,rows_at]
  rfl

theorem charge_at {xs : List Word} {width : Nat} (s : Spec) (host : Host) (calls : Nat)
    (bounded : xs.length ≤ width) :
    (fill s host xs calls).charge.Le (s.atWidth width).ceiling := by
  rw [← fill_at s host calls bounded]
  exact charge_le ..

theorem Spec.atWidth_le (spec : Spec) (width : Nat) :
    (spec.atWidth width).ceiling.Le spec.ceiling :=
  ⟨Nat.add_le_add_left (Nat.mul_le_mul_left 31 (Nat.min_le_left ..)) _,Nat.le_refl _,Nat.le_refl _⟩

end Lorenz.Plugin.Lookup
