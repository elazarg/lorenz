import Proofs.OwnedFramePath

/-! Exact result and receipt of the checked export, including the setup,
one or two attempts, cleanup on the chosen path and the outer call. -/
namespace Lorenz.Library.OwnedFrame
open Store Path

private theorem cost_eq (n z s : Nat) : cost n z s = charge n z s := by
  simp only [cost, charge]
  split <;> (try split) <;> (try split) <;>
    simp [failed, direct, rescued, planned, refused, emitted, setup, release,
      Usage.seq, Usage.invoke, Usage.tick, Usage.zero,
      Demand.seq, Demand.zero, Demand.ofGate] <;> omega

/-- The result describes the selected path even when the caller cannot pay it.
Admission still checks the complete peaks, including any later-refunded gate. -/
theorem run (xs : List Word) (free : Nat) :
    program.run sem (Buffer.ofList xs, ()) free =
    ((result xs free, ()), charge xs.length (xs.count 0) free) := by
  rw [checked, Path.eval, cost_eq]

theorem admitted (xs : List Word) (b : Budget) :
    program.admit sem (Buffer.ofList xs, ()) b =
      let u := charge xs.length (xs.count 0) b.cells
      if u.Fits b then some ((result xs b.cells, ()), u) else none := by
  simp only
  split
  · exact (Prog.admit_iff valid _ _ _ _).mpr ⟨run xs b.cells, by assumption⟩
  · rename_i short
    cases h : program.admit sem (Buffer.ofList xs, ()) b with
    | none => rfl
    | some r =>
      obtain ⟨same, paid⟩ := (Prog.admit_iff valid _ _ _ _).mp h
      rw [run] at same
      rw [← same] at paid
      exact False.elim (short paid)

/-- For every encodable input there is a whole interval of step grants
on which *exactly one* free-cell count above the setup minimum is denied.
At this size the successful retry adds a write pass after two plans. -/
theorem retry_gap (xs : List Word) (draw free : Nat) (fits : (Frames.frame xs).length ≤ 4096)
    (enough : 31 + 17*xs.length + 5*xs.count 0 ≤ draw)
    (short : draw < 42 + 25*xs.length + 7*xs.count 0) :
    (program.admit sem (Buffer.ofList xs, ()) ⟨draw,free,2⟩).isSome ↔
      2 ≤ free ∧ free ≠ (Frames.frame xs).length + 1 := by
  rw [Frames.wire_length] at fits ⊢
  simp only [admitted, charge, ite_eq_right (Nat.not_lt_of_ge fits)]
  repeat' split
  all_goals simp [Usage.Fits, Demand.ofGate] at * <;> omega

end Lorenz.Library.OwnedFrame
