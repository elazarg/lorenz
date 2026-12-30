import Lorenz.Resource

/-!
# Budget alternatives

A delivery guarantee can hold under several incomparable grants.
To minimize one coordinate, first fix the other two and discard
unaffordable offers. The minimum comes from a complete feasible
offer, so it cannot mix the prices of different paths.
-/
namespace Lorenz.Budget

def Covers (b q : Budget) : Prop :=
  q.steps ≤ b.steps ∧ q.cells ≤ b.cells ∧ q.frames ≤ b.frames

def Funds (b : Budget) (offers : List Budget) : Prop :=
  ∃ q ∈ offers, b.Covers q

/-- The least storage that works with the stated steps and frames. -/
def leastCells (offers : List Budget) (steps frames : Nat) : Option Nat :=
  ((offers.filter fun q => q.steps ≤ steps && q.frames ≤ frames).map (·.cells)).min?

/-- The least work that suffices at this storage and frame limit. -/
def leastSteps (offers : List Budget) (cells frames : Nat) : Option Nat :=
  ((offers.filter fun q => q.cells ≤ cells && q.frames ≤ frames).map (·.steps)).min?

private theorem minimum (xs : List Nat) (k : Nat) :
    (∃ n, xs.min? = some n ∧ n ≤ k) ↔ ∃ n ∈ xs, n ≤ k := by
  constructor
  · rintro ⟨n,eq,le⟩
    exact ⟨n,List.min?_mem eq,le⟩
  · rintro ⟨n,mem,le⟩
    obtain ⟨m,eq⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem mem)
    exact ⟨m,eq,Nat.le_trans ((List.min?_eq_some_iff.mp eq).2 n mem) le⟩

theorem leastCells_iff (offers : List Budget) (b : Budget) :
    (∃ n, leastCells offers b.steps b.frames = some n ∧ n ≤ b.cells) ↔ b.Funds offers := by
  rw [leastCells, minimum]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Funds, Covers]
  constructor
  · rintro ⟨_,⟨q,⟨mem,s,f⟩,rfl⟩,c⟩
    exact ⟨q,mem,s,c,f⟩
  · rintro ⟨q,mem,s,c,f⟩
    exact ⟨_,⟨q,⟨mem,s,f⟩,rfl⟩,c⟩

theorem leastSteps_iff (offers : List Budget) (b : Budget) :
    (∃ n, leastSteps offers b.cells b.frames = some n ∧ n ≤ b.steps) ↔ b.Funds offers := by
  rw [leastSteps, minimum]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Funds, Covers]
  constructor
  · rintro ⟨_,⟨q,⟨mem,c,f⟩,rfl⟩,s⟩
    exact ⟨q,mem,s,c,f⟩
  · rintro ⟨q,mem,s,c,f⟩
    exact ⟨_,⟨q,⟨mem,c,f⟩,rfl⟩,s⟩

end Lorenz.Budget
