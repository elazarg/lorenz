import Lorenz.Proof.Client

/-!
# What buys a completed reading?

Apply the general profile laws to the exact example text. The first
answer covers funding the program, including a refused append. The
others require the new reading to appear and the pending ID to clear.
-/
namespace Lorenz.Ingest
open Named Store

def source := Source.single (include_str "../examples/ingest.lor")

def delivered (steps : Nat) : Verify.Goal :=
  ⟨steps, 2, .exact [[99], [], [11,23,31]], []⟩

private def report (x : source.Client) := do
  let p := x.parsed.block.code
  let fromSeven ← Profile.table p 7 Evaluate.changes
  let fromZero ← Profile.table p 0 Evaluate.changes
  return ((Profile.enough fromSeven, Profile.steps fromSeven, Profile.frames fromSeven),
          [56,50,45].map fun d => Profile.required (delivered d) fromZero)

private theorem checked :
    source.client?.bind report = some ((true,56,2), [some 9, some 11, none]) := by
  decide +kernel

/-- All answers refer to the same linked source. A floor of seven
suffices for funding at 56 steps. Delivery needs a higher floor. -/
theorem exact : ∃ x : source.Client, source.client? = some x ∧
    (∀ draw depth, (∀ s ≥ 7, x.parsed.block.code.admit sem () ⟨draw,s,depth⟩ =
        some (x.parsed.block.code.run sem () s)) ↔ 56 ≤ draw ∧ 2 ≤ depth) ∧
    (∀ n, 9 ≤ n ↔ ∀ s ≥ n, Verify.Holds x.parsed.block.code (delivered 56) s) ∧
    (∀ n, 11 ≤ n ↔ ∀ s ≥ n, Verify.Holds x.parsed.block.code (delivered 50) s) ∧
    (∀ n, ¬ ∀ s ≥ n, Verify.Holds x.parsed.block.code (delivered 45) s) := by
  obtain ⟨x, loaded, checkedRows⟩ := Option.bind_eq_some_iff.mp checked
  simp [report, Option.bind_eq_some_iff] at checkedRows
  obtain ⟨_, seven, _, zero, ⟨cells, draw, depth⟩, high, middle, low⟩ := checkedRows
  refine ⟨x, loaded, ?_, ?_, ?_, ?_⟩
  · intro d h
    simp [Profile.funding_iff seven, cells, draw, depth]
  · intro n
    simpa [high] using Profile.least_storage zero (delivered 56) n
  · intro n
    simpa [middle] using Profile.least_storage zero (delivered 50) n
  · intro n
    simp [← Profile.least_storage zero, low]

end Lorenz.Ingest
