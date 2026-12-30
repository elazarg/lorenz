import Lorenz.Offers
import Proofs.FrameReceipt

/-!
# All-input delivery under a choice of grants

An all-zero payload attains both worst cases. With one extra cell the
first reservation always succeeds. At the smaller cell grant the worst
case pays for a second planning pass. A single rectangle misses a valid
tradeoff. This claim concerns delivery, not just a funded return.
-/
namespace Lorenz.Library.FrameDelivery
open Store FrameTarget

def Sent (xs : List Word) (b : Budget) : Prop :=
  ∃ u, Owner.invoke OwnedFrame.program xs () b =
    some ((.inl (Buffer.ofList (Frames.frame xs)), ()),u)

def Delivers (n : Nat) (b : Budget) : Prop :=
  ∀ xs : List Word, xs.length ≤ n → Sent xs b

/-- A delivery is a paid left return. A funded right is still a refusal. -/
theorem sent_iff (xs : List Word) (b : Budget) :
    Sent xs b ↔
      let r := plan xs.length (xs.count 0) b.cells
      2 ≤ b.frames ∧ xs.length + 3 ≤ b.cells ∧ r.draw ≤ b.steps ∧ 2 ≤ r.path := by
  unfold Sent
  rw [FrameReceipt.source]
  simp only [FrameReceipt.summary, FrameReceipt.paid, FrameReceipt.arm]
  split
  · split
    · exact iff_of_true ⟨_,rfl⟩ (by omega)
    · simp_all
  · simp only [reduceCtorEq,exists_false, false_iff]; omega

def direct (n : Nat) : Budget := ⟨34 + 23*n, 3*n + 5, 2⟩
def retry (n : Nat) : Budget := ⟨45 + 33*n, 3*n + 4, 2⟩

/-- Beyond 2047, at least one payload exceeds the 4096-word wire limit. -/
def offers (n : Nat) : List Budget :=
  if 2*n + 2 ≤ 4096 then [direct n, retry n] else []

private theorem offer_iff (n : Nat) (b : Budget) :
    b.Funds (offers n) ↔
      2*n+2 ≤ 4096 ∧ 2 ≤ b.frames ∧
      ((34+23*n ≤ b.steps ∧ 3*n+5 ≤ b.cells) ∨
       (45+33*n ≤ b.steps ∧ 3*n+4 ≤ b.cells)) := by
  unfold offers
  split <;> simp [Budget.Funds, Budget.Covers, direct, retry] <;> omega

theorem zeroes (n : Nat) (b : Budget) :
    Sent (List.replicate n 0) b ↔ b.Funds (offers n) := by
  rw [sent_iff, offer_iff]
  simp only [List.length_replicate, List.count_replicate_self, plan]
  repeat' split
  all_goals simp <;> omega

theorem complete (n : Nat) (b : Budget) : Delivers n b ↔ b.Funds (offers n) := by
  constructor
  · exact fun all => (zeroes n b).mp (all _ (by simp))
  · intro paid xs len
    have grant := (offer_iff n b).mp paid
    have count : xs.count 0 ≤ xs.length := List.count_le_length ..
    rw [sent_iff]
    simp only [plan]
    repeat' split
    all_goals simp only <;> omega

theorem minimum_cells (n : Nat) (b : Budget) :
    (∃ c, Budget.leastCells (offers n) b.steps b.frames = some c ∧ c ≤ b.cells) ↔ Delivers n b :=
  (Budget.leastCells_iff _ _).trans (complete n b).symm

theorem minimum_steps (n : Nat) (b : Budget) :
    (∃ s, Budget.leastSteps (offers n) b.cells b.frames = some s ∧ s ≤ b.steps) ↔ Delivers n b :=
  (Budget.leastSteps_iff _ _).trans (complete n b).symm

end Lorenz.Library.FrameDelivery
