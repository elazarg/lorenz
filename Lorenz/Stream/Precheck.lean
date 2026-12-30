import Lorenz.Stream.Repeat

/-!
# Separating validation from delivery

A visit can inspect its position and any immutable data. On rejection
it invalidates the result and exits the loop. Otherwise it can update
an accumulator, including pending output. The accumulator never affects
which position comes next or which positions are rejected.

For a caller that sees only accepted results, validation can therefore
run in a separate scan. Neither intermediate output nor cost is claimed
to agree. The position type can model a wrapping machine index.
-/
namespace Lorenz.Stream.Fold.Validation

inductive Mode where
  | fused
  | check
  | process
  deriving DecidableEq

structure State (ι α : Type) where
  pos : ι
  valid : Bool
  value : α

variable {ι α : Type} (next : ι → ι) (bad : ι → Bool) (update : ι → α → α)

def step (m : Mode) (s : State ι α) : State ι α × Bool :=
  if m ≠ .process ∧ bad s.pos then
    ({s with valid := false}, true)
  else
    (⟨next s.pos, s.valid, if m = .check then s.value else update s.pos s.value⟩, false)

/-- Hide the private cursor on return. The next pass starts at the
same initial position. A rejection keeps the partial accumulator. -/
def pass (m : Mode) (n : Nat) (i : ι) (s : Bool × α) : Bool × α :=
  let r := repeatUntil (step next bad update m) n ⟨i,s.1,s.2⟩
  (r.valid,r.value)

def observe (s : Bool × α) : Option α := if s.1 then some s.2 else none

def clear : Nat → ι → Bool
  | 0, _ => true
  | n+1, i => !bad i && clear n (next i)

def applyAll : Nat → ι → α → α
  | 0, _, a => a
  | n+1, i, a => applyAll n (next i) (update i a)

/-- Validation stops at the first failure. A rejected input cannot
be rehabilitated by a subsequent clean scan. -/
theorem check (n : Nat) (i : ι) (s : Bool × α) :
    pass next bad update .check n i s = (s.1 && clear next bad n i, s.2) := by
  induction n generalizing i with
  | zero => simp [pass,repeatUntil,clear]
  | succ n ih =>
    cases fail : bad i <;> simp [pass,repeatUntil,step,fail,clear]
    simpa [pass] using ih (next i)

theorem process (n : Nat) (i : ι) (s : Bool × α) :
    pass next bad update .process n i s = (s.1,applyAll next update n i s.2) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp [pass,repeatUntil,step,applyAll]
    simpa [pass] using ih (next i) (s.1,update i s.2)

theorem fused (n : Nat) (i : ι) (s : Bool × α) :
    observe (pass next bad update .fused n i s) =
      if s.1 && clear next bad n i then some (applyAll next update n i s.2) else none := by
  induction n generalizing i s with
  | zero => simp [pass,repeatUntil,clear,observe,applyAll]; rfl
  | succ n ih =>
    cases fail : bad i <;> simp [pass,repeatUntil,step,fail,clear,observe,applyAll]
    simpa [pass,observe] using! ih (next i) (s.1,update i s.2)

/-- Both strategies skip processing if validation has already failed.
The separate validation scan can still run when the initial flag is false. -/
theorem hoist (n : Nat) (i : ι) (s : Bool × α) :
    (if s.1 then observe (pass next bad update .fused n i s) else none) =
      (let v := pass next bad update .check n i s
       if v.1 then observe (pass next bad update .process n i v) else none) := by
  rw [fused,check]
  simp only [process,observe]
  cases s.1 <;> cases clear next bad n i <;> rfl

end Lorenz.Stream.Fold.Validation
