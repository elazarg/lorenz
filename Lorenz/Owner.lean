import Lorenz.Store
import Lorenz.Admission

/-!
# A call on a fresh dense owner

The incoming array occupies one cell for the owner and one for each
initialized word. Other parameters are already supplied by the caller.
The procedure includes its dispatch. A returned owner remains live.
-/
namespace Lorenz.Owner
open Store

def stage (n : Nat) : Usage :=
  ⟨.ofGate (n + 3) 0, .ofGate (n + 1) 0, .zero⟩

/-- A single prepaid write realizes the dense buffer used by the driver, even at n=0. -/
theorem stage_eq (xs : List Word) (cells : Nat) (enough : xs.length + 1 ≤ cells) :
    let b := sem .newBuffer () cells
    let r := sem (.reserve xs.length) b.1 (b.2.cells.remaining cells)
    ∃ p, r.1 = .inl p ∧
      let w := sem .write (p, fun i => xs.toArray[i]?.getD 0) (cells - (xs.length + 1))
      w.1 = Buffer.ofList xs ∧ b.2.seq (r.2.seq w.2) = stage xs.length := by
  let p : Pending := ⟨⟨[], xs.length, Nat.zero_le _⟩, xs.length, by simp⟩
  have ready : xs.length ≤ allocate.cells.remaining cells := by
    simp only [allocate, Demand.remaining, Demand.ofGate]; omega
  refine ⟨p, ?_, ?_, ?_⟩
  · cases h : xs.length <;> simp [sem, Buffer.empty, Buffer.ofList, Buffer.reserve, p, h] at *
    exact ready
  · have data : (List.range xs.length).map (fun i => xs.toArray[i]?.getD 0) = xs := by
      apply List.ext_getElem (by simp)
      intro i _ hi
      simp [List.getElem?_eq_getElem hi]
    simp only [sem, write, p, data, Buffer.ofList, List.nil_append]
  · simp only [sem, Buffer.empty, Buffer.ofList, Buffer.reserveUsage, List.length_nil,
      Nat.zero_add, Nat.mul_zero, Nat.max_zero, ready, ite_true]
    split <;> simp [Usage.seq, Usage.tick, allocate, Demand.ofGate, Demand.seq, Demand.zero,
      Usage.zero, stage, -List.length_eq_zero_iff] <;> omega

theorem stage_valid (n : Nat) : (stage n).Valid := by
  simp [stage, Usage.Valid, Demand.Valid, Demand.ofGate, Demand.zero]

theorem remaining (n : Nat) (b : Budget) :
    (stage n).remaining b = ⟨b.steps - (n+3), b.cells - (n+1), b.frames⟩ := by
  simp [stage, Usage.remaining, Demand.ofGate, Demand.remaining, Demand.zero]
  all_goals omega

section
variable {α β : Type} (p : Prog Op α β) (n : Nat) (x : α) (b : Budget)

/-- Apply the staging gate to an already packed input. At a procedure
boundary the caller proves its view contains exactly one dense array of
length `n` and the supplied scalar parameters. -/
def staged : Option (β × Usage) :=
  let u := stage n
  if u.Fits b then
    (p.admit sem x (u.remaining b)).map fun r =>
      (r.1, u.seq r.2)
  else none

/-- Reduce this interface to a reference execution with free cells,
including both the entry check and every gate inside the callee. -/
theorem staged_of_run {out : β} {work : Usage}
    (step : p.run sem x (b.cells - (n + 1)) = (out,work)) :
    let total := (stage n).seq work
    staged p n x b = if total.Fits b then some (out,total) else none := by
  unfold staged
  simp only [Usage.seq_fits (stage_valid _)]
  let rest := (stage n).remaining b
  have actual : rest.cells = b.cells - (n + 1) := by rw [show rest = _ from remaining _ _]
  rw [← actual] at step
  by_cases funded : (stage n).Fits b
  · simp only [funded, ite_true, true_and]
    by_cases paid : work.Fits rest
    · have admitted := (Prog.admit_iff valid p _ rest _).mpr ⟨step,paid⟩
      rw [admitted, ite_eq_left paid]; rfl
    · have denied : p.admit sem x rest = none := by
        apply Option.eq_none_iff_forall_not_mem.mpr
        intro r ok
        obtain ⟨eq,fit⟩ := (Prog.admit_iff valid _ _ _ _).mp ok
        rw [step] at eq
        rw [← eq] at fit
        exact paid fit
      rw [denied,ite_eq_right paid]; rfl
  · simp [funded]

end

variable {α β : Type} (p : Prog Op (Buffer × α) β)
    (xs : List Word) (args : α) (b : Budget)

/-- Staging is mandatory. A refused allocation *within* the call
can still return a funded result, with its tag and remaining owner. -/
def invoke : Option (β × Usage) :=
  staged p xs.length (Buffer.ofList xs, args) b

theorem invoke_of_run {out : β} {work : Usage}
    (step : p.run sem (Buffer.ofList xs, args) (b.cells - (xs.length + 1)) = (out,work)) :
    let total := (stage xs.length).seq work
    invoke p xs args b = if total.Fits b then some (out,total) else none :=
  staged_of_run p xs.length _ b step

end Lorenz.Owner
