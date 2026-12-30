import Lorenz.Owner.Plan
import Lorenz.FlowStore

/-! Composition preserves both the complete output view and the exact
usage. No admission or upper-bound hypothesis is needed at a join. -/
namespace Lorenz.Owner
open Static Store Fact

theorem Plan.reserveAt_eq (b : Buffer) (w s : Nat) (pack : Tree → Tree) :
    Plan.reserveAt b.spare b.data w s pack =
      ((b.reserve w s).elim (fun p => Tree.inl (pack (pendingSize.view p)))
        (fun old => Tree.inr (pack (bufferSize.view old))), b.reserveUsage w s) := by
  have := b.fits
  have fits : w ≤ b.spare ↔ b.data.length + w ≤ b.cap := by unfold Buffer.spare; omega
  have cap : b.data.length + b.spare = b.cap := by unfold Buffer.spare; omega
  simp only [reserveAt, fits, cap, Buffer.reserve, Buffer.reserveUsage]
  split
  · rfl
  · split <;> rfl

private theorem push_eq (b : Buffer) (v : Word) (s : Nat) :
    Plan.push.eval (.pair (bufferSize.view b) (wordSize.view v)) s =
      some (bufferSize.view (push b v).1, (push b v).2) := by
  have := b.fits
  have spare : 0 < b.spare ↔ b.data.length < b.cap := by unfold Buffer.spare; omega
  simp only [bufferSize,wordSize, Plan.eval,push,spare,BitVec.ofNat_toNat]
  split
  · simp [Buffer.spare, Nat.sub_sub]
  · have eq : b.cap = b.data.length := by omega
    simp [Buffer.spare, eq]

namespace Witness

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

def prim : {α β : Type} → (op : Op α β) →
    Option (Witness (inputSize op) (outputSize op) (.prim op))
  | _, _, .newBuffer => some ⟨.newBuffer, fun _ _ => rfl⟩
  | _, _, .drop => some ⟨.drop, by
    intro b s
    have cap : b.data.length + b.spare = b.cap := by
      have := b.fits
      unfold Buffer.spare
      omega
    change some (Fact.Tree.atom 0, Store.release (1 + (b.data.length + b.spare))) = _
    rw [cap]
    rfl⟩
  | _, _, .reserve n => some ⟨.reserve n, fun b s =>
    congrArg some (Plan.reserveAt_eq b n s id)⟩
  | _, _, .save x => some ⟨.save x, fun _ _ => rfl⟩
  | _, _, .release => some ⟨.release, fun _ _ => rfl⟩
  | _, _, .cancel => some ⟨.cancel, fun _ _ => rfl⟩
  | _, _, .pushWord => some ⟨.push, fun (b,v) s => push_eq b v s⟩
  | _, _, _ => none

def seq {p : Prog Op α β} {q : Prog Op β γ}
    (a : Witness i j p) (b : Witness j k q) : Witness i k (.seq p q) where
  plan := .seq a.plan b.plan
  sound := by
    intro x s
    simp only [Plan.eval, a.sound, b.sound, bind, Option.bind, Prog.run, Prog.thenRun]
    rfl

def first {p : Prog Op α β} (a : Witness i j p) :
    Witness (pair i k) (pair j k) (.first p) where
  plan := .first a.plan
  sound := by
    rintro ⟨x,y⟩ s
    simp only [pair, Plan.eval, a.sound, Prog.run]
    rfl

def branch {p : Prog Op α γ} {q : Prog Op β γ}
    (a : Witness i k p) (b : Witness j k q) : Witness (sum i j) k (.branch p q) where
  plan := .branch a.plan b.plan
  sound := by
    rintro (x|y) s
    · exact a.sound x s
    · exact b.sound y s

def call {p : Prog Op α β} (a : Witness i j p) : Witness i j (.call p) where
  plan := .call a.plan
  sound := by
    intro x s
    simp only [Plan.eval, a.sound, Prog.run]
    rfl

end Witness
end Lorenz.Owner
