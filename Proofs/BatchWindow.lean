import Proofs.BatchAppend

/-! The caller can withhold some cells to fund a useful refusal.
The promise covers every report of up to k triples, including empty. -/
namespace Lorenz.Library.Batch.Window
open BatchAppend

def capacity (d j : Nat) := live d (3*j) + grow d (3*j)

def Safe (d k fuel cells : Nat) : Prop :=
  ∀ j, j ≤ k → (charge d (3*j) cells).Fits ⟨fuel,cells,2⟩

/-- Give the largest safe cell grant up to the caller's offer.
Zero stands for no grant, since even empty arrays require two headers. -/
def choose (d k fuel space : Nat) : Nat :=
  if k = 0 then
    if d+12 ≤ fuel ∧ d+2 ≤ space then space else 0
  else if fuel < 2*d+15*k+11 then 0
  else
    let j := (fuel-(2*d+12))/24
    let cells := if k ≤ j then space else min space (capacity d (j+1) - 1)
    if d+3*k+2 ≤ cells then cells else 0

theorem capacity_mono (d : Nat) {i j : Nat} (le : i ≤ j) : capacity d i ≤ capacity d j := by
  simp only [capacity,live,grow]
  split <;> split <;> omega

/-- A positive report must always be able to pay the refusal cost. If
its write is unaffordable, the cell grant must rule out that resize. -/
private theorem paid (d j fuel cells : Nat) :
    (charge d (3*j) cells).Fits ⟨fuel,cells,2⟩ ↔
      d+3*j+2 ≤ cells ∧ (if j = 0 then d+12 else 2*d+15*j+11) ≤ fuel ∧
      (j ≤ (fuel-(2*d+12))/24 ∨ cells < capacity d j) := by
  rw [paid_iff d (3*j) ⟨fuel,cells,2⟩]
  by_cases z : j = 0
  · simp [z,charge,Demand.ofGate,live]
  have pos : 3*j ≠ 0 := by omega
  by_cases room : fits d (3*j) cells <;>
    simp only [charge,pos,z,room,ite_true,ite_false,Demand.ofGate] <;>
    simp only [capacity,fits,live] at * <;> omega

/-- The largest report sets the minimum grant. The first report whose
write exceeds the fuel sets an exclusive ceiling, unless it lies beyond k. -/
theorem safe_iff (d k fuel cells : Nat) :
    Safe d k fuel cells ↔
      d+3*k+2 ≤ cells ∧ (if k = 0 then d+12 else 2*d+15*k+11) ≤ fuel ∧
      (k ≤ (fuel-(2*d+12))/24 ∨ cells < capacity d ((fuel-(2*d+12))/24+1)) := by
  let j := (fuel-(2*d+12))/24
  constructor
  · intro h
    obtain ⟨room,steps,_⟩ := (paid ..).mp (h k (Nat.le_refl _))
    refine ⟨room,steps,?_⟩
    by_cases all : k ≤ j
    · exact .inl all
    have stop := ((paid ..).mp (h (j+1) (by omega))).2.2
    exact .inr (stop.resolve_left (by omega))
  · rintro ⟨room,steps,upper⟩ i le
    rw [paid]
    refine ⟨by omega,?_,?_⟩
    · split <;> split at steps <;> omega
    by_cases short : i ≤ j
    · exact .inl short
    exact .inr (Nat.lt_of_lt_of_le (upper.resolve_left (by omega)) (capacity_mono d (by omega)))

private theorem optimal (d k fuel space : Nat) :
    choose d k fuel space ≤ space ∧
    (choose d k fuel space ≠ 0 → Safe d k fuel (choose d k fuel space)) ∧
    ∀ cells, cells ≤ space → Safe d k fuel cells → cells ≤ choose d k fuel space := by
  simp only [choose,safe_iff]
  repeat' split
  all_goals refine ⟨?_,?_,?_⟩ <;> intros <;> omega

theorem choose_le (d k fuel space : Nat) : choose d k fuel space ≤ space :=
  (optimal d k fuel space).1

theorem chosen {d k fuel space : Nat} (h : choose d k fuel space ≠ 0) :
    Safe d k fuel (choose d k fuel space) :=
  (optimal d k fuel space).2.1 h

theorem greatest {d k fuel space cells : Nat} (offer : cells ≤ space)
    (safe : Safe d k fuel cells) : cells ≤ choose d k fuel space :=
  (optimal d k fuel space).2.2 cells offer safe

theorem refused_iff (d k fuel space : Nat) :
    choose d k fuel space = 0 ↔ ¬ ∃ cells, cells ≤ space ∧ Safe d k fuel cells := by
  constructor
  · rintro none ⟨cells,offer,safe⟩
    have := greatest offer safe
    have := ((safe_iff ..).mp safe).1
    omega
  · intro h
    exact Decidable.byContradiction fun ok => h ⟨_,choose_le ..,chosen ok⟩

/-- For any promised report, a write is funded at the chosen grant
exactly when some safe grant permits it. This includes an empty report,
which needs the two headers and no resize. -/
theorem write_iff (d k fuel space : Nat) {j : Nat} (le : j ≤ k) :
    let c := choose d k fuel space
    (charge d (3*j) c).Fits ⟨fuel,c,2⟩ ∧ capacity d j ≤ c ↔
      ∃ cells, cells ≤ space ∧ Safe d k fuel cells ∧ capacity d j ≤ cells := by
  have positive : 0 < capacity d j := by unfold capacity live; omega
  constructor
  · rintro ⟨_,room⟩
    exact ⟨_,choose_le ..,chosen (by omega),room⟩
  · rintro ⟨cells,offer,safe,room⟩
    have enough := Nat.le_trans room (greatest offer safe)
    exact ⟨chosen (by omega) j le,enough⟩

-- Two triples need 20 cells to grow a three-word destination.
-- At 47 steps a refusal is affordable. At 66 the write is affordable too.
example : choose 3 2 47 20 = 19 := by decide +kernel
example : choose 3 2 66 20 = 20 := by decide +kernel

end Lorenz.Library.Batch.Window
