import Lorenz.OutcomeDemand
import Proofs.WorkerPrice

/-! The caller observes delivery or refusal and reserves steps accordingly. -/
namespace Lorenz.Library.Worker
open Store Demand

set_option maxRecDepth 8192

/-- Positive credit and a full log. A true result means delivery. -/
def alternatives (n : Nat) : List (Bool × Demand) :=
  [(true, .ofGate (n + 9) 0), (false, .ofGate (n + 7) n)]

def stepExit (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) : Bool × Demand :=
  let r := (send.body.selected .original).code.run sem ((q,b),v,()) s
  (r.1.1.isLeft, r.2.steps)

variable {q : Quota "Calls"} {b : Buffer}

private theorem exitPrice {v : Word} {s : Nat} {result : Sum Job Job}
    (credit : 0 < q.balance) (full : b.spare = 0) (out : Outcome q b v s result) :
    (result.isLeft, (sendPrice q b result).steps) =
      if b.required 1 ≤ s - 1 then (true, .ofGate (b.data.length + 9) 0)
      else (false, .ofGate (b.data.length + 7) b.data.length) := by
  cases result with
  | inl job =>
    rw [ite_eq_left out.2.1]
    simp [sendPrice, full]
  | inr job =>
    have short := out.2.resolve_left (Nat.ne_of_gt credit)
    rw [ite_eq_right (Nat.not_le.mpr short)]
    simp [sendPrice, Nat.ne_of_gt credit]

/-- Project the actual run to its result tag and step demand. -/
theorem stepExit_eq (credit : 0 < q.balance) (full : b.spare = 0) (v : Word) (s : Nat) :
    stepExit q b v s =
      if b.required 1 ≤ s - 1 then (true, .ofGate (b.data.length + 9) 0)
      else (false, .ofGate (b.data.length + 7) b.data.length) := by
  obtain ⟨out, price⟩ := send_receipt q b v s
  unfold stepExit
  dsimp only
  rw [price]
  exact exitPrice (v := v) (s := s) credit full out

/-- Every storage grant with room for the fee selects a listed path,
and each path has a witness. The frame and cells are separate grants. -/
theorem alternatives_iff (credit : 0 < q.balance) (full : b.spare = 0) (v : Word)
    (p : Bool × Demand) :
    p ∈ alternatives b.data.length ↔ ∃ s ≥ 1, stepExit q b v s = p := by
  have pos : 0 < b.required 1 := by
    unfold Buffer.spare at full
    unfold Buffer.required
    split <;> omega
  simp only [alternatives, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨b.required 1 + 1, by omega, by simp [stepExit_eq credit full]⟩
    · exact ⟨1, by decide, by simp [stepExit_eq credit full, Nat.ne_of_gt pos]⟩
  · rintro ⟨s, _, rfl⟩
    rw [stepExit_eq credit full]
    split <;> simp

/-- One initial step grant, with the reserve chosen after seeing the result. -/
theorem funding_iff (credit : 0 < q.balance) (full : b.spare = 0) (v : Word)
    (reserve : Bool → Nat) (budget : Nat) :
    requiredFor (alternatives b.data.length) reserve ≤ budget ↔
      ∀ s ≥ 1, let p := stepExit q b v s
               p.2.peak ≤ budget ∧ reserve p.1 ≤ p.2.remaining budget := by
  have valid : ∀ p ∈ alternatives b.data.length, p.2.Valid := by
    simp [alternatives, Demand.valid_ofGate]
  rw [requiredFor_iff valid]
  simp only [alternatives_iff credit full v]
  constructor
  · exact fun h s hs => h _ ⟨s,hs,rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩
    exact h s hs

/-- Protect 14 steps only if the primary refused. -/
def backup (delivered : Bool) := if delivered then 0 else 14

theorem backup_price :
    requiredFor (alternatives 12) backup = 21 ∧
    requiredFor (alternatives 12) (fun _ => 14) = 35 := by decide

/-- Swap the two net debits. The common peak and maximum debit are
unchanged. Forgetting the result would hide an unaffordable fallback. -/
theorem swapped_debits :
    let swapped : List (Bool × Demand) :=
      [(true, .ofGate 21 14), (false, .ofGate 21 0)]
    requiredFor swapped (fun _ => 0) = requiredFor (alternatives 12) (fun _ => 0) ∧
    requiredFor swapped backup = 35 := by decide

/-- Raising just the refusal peak to 21 is invisible to a caller
funding both outcomes. A caller that knows the resize must fail can
distinguish it at 19 steps. The raised peak is a model perturbation. -/
theorem known_refusal :
    let raised : List (Bool × Demand) :=
      [(true, .ofGate 21 0), (false, .ofGate 21 14)]
    (∀ k, requiredFor raised k = requiredFor (alternatives 12) k) ∧
    requiredFor (raised.filter (fun p => !p.1)) (fun _ => 0) = 21 ∧
    requiredFor ((alternatives 12).filter (fun p => !p.1)) (fun _ => 0) = 19 := by
  refine ⟨fun k => ?_, by decide⟩
  simp [alternatives, requiredFor, required, seq, ofGate]
  omega

end Lorenz.Library.Worker
