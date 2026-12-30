import Lorenz.Proof
import Lorenz.Proof.Natural
import Proofs.BatchQuoteBytes
import Proofs.BatchChoices

/-! Identify the eight natural-valued projections of the Lorenz helper
with the accounts used in the selection and delivery proofs. -/
namespace Lorenz.Library.Batch.Quote
open Scalar WithPolicy

def key : Choice → Nat
  | .rows => 0
  | .fast => 1
  | .original => 2

def limits : Nat → Nat
  | 0 => 2
  | 1 => 13104
  | 2 => 4096
  | 3 => 7
  | _ => 0

def params (c : Choice) (b d axis : Nat) : Nat → Nat
  | 0 => key c
  | 1 => b
  | 2 => d
  | 3 => axis
  | _ => 0

def field (q : Account) : Nat → Nat
  | 0 => q.source.steps
  | 1 => q.source.cells
  | 2 => q.source.frames
  | 3 => q.owner.steps
  | 4 => q.owner.cells
  | 5 => q.owner.frames
  | 6 => q.calls
  | _ => q.guestOps

def read (c : Choice) (b d axis : Nat) := (formula.val.natural (params c b d axis)).value

private def projection (c : Choice) (b d : Nat) : Account :=
  let partialBill := (Batch.envelope b).decoder
  let full := (WithPolicy.envelope c.provider b).total
  let own := ownerQuote d (min (maxReport b) (4096-d))
  ⟨⟨if b ≤ 2560 then full.steps else partialBill.steps,
    if b ≤ 2560 then full.cells else partialBill.cells,1⟩,
   ⟨if b ≤ 2560 then own.steps else 0,if b ≤ 2560 then own.cells else 0,
    if b ≤ 2560 then 2 else 0⟩,
   if b ≤ 2560 then maxCalls b else 1,
   if b ≤ 2560 then c.meter.ceiling b else BatchOperations.decode b⟩

private def tuple (f : Nat → Nat) := (f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7)

/-- One kernel reduction for the entire selection table. -/
private theorem visible : ∀ b d : Nat,
    (formula.val.naturalPrice limits,
     tuple (read .rows b d),tuple (read .fast b d),tuple (read .original b d)) =
    (true,tuple (field (projection .rows b d)),
     tuple (field (projection .fast b d)),tuple (field (projection .original b d))) := by
  kernel_rfl

theorem no_wrap : formula.val.naturalPrice limits := by
  have h := visible 0 0
  simp only [Prod.mk.injEq] at h
  exact h.1

private theorem projection_eq (c : Choice) (b d : Nat) (fits : b ≤ 13104) :
    projection c b d = c.account b d := by
  have guest : c.meter.atLength b = if b ≤ 2560 then c.meter.ceiling b
      else if b ≤ 13104 then BatchOperations.decode b else 0 := rfl
  simp only [projection,Choice.account,forecast,guest,ite_eq_left fits]
  by_cases small : b ≤ 2560
  · simp only [ite_eq_left small]
    cases c <;> rfl
  · simp only [ite_eq_right small]
    rfl

private theorem each {f g : Nat → Nat} (h : tuple f = tuple g) (axis : Nat)
    (supported : axis < 8) : f axis = g axis := by
  simp only [tuple,Prod.mk.injEq] at h
  obtain ⟨a,b,c,d,e,k,l,m⟩ := h
  match axis with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact k
  | 6 => exact l
  | 7 => exact m
  | _+8 => omega

theorem account (c : Choice) (b d axis : Nat) (fits : b ≤ 13104) (supported : axis < 8) :
    read c b d axis = field (c.account b d) axis := by
  have h := visible b d
  simp only [Prod.mk.injEq] at h
  rw [← projection_eq c b d fits]
  refine each ?_ axis supported
  cases c with
  | rows => exact h.2.1
  | fast => exact h.2.2.1
  | original => exact h.2.2.2

end Lorenz.Library.Batch.Quote
