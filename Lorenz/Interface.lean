import Lorenz.Allowance
import Lorenz.Debit
import Lorenz.Post.Path
import Lorenz.Admission
import Lorenz.FlowStore
import Lorenz.Offer
import Lorenz.Potential

/-!
# Static admission for typed store programs

The frontend records the logical size of each type, counting initialized
words and the slots promised to a pending write. These measures have no
runtime cost. A branch retains the larger of its two growth bounds. A loop
calculates a uniform size bound once for all of its visits.
-/

namespace Lorenz

/-- The pool body may publish. The outer wrapper alone can introduce
or return grants. Check both arms and the bodies of zero-visit loops. -/
inductive Authority where
  | procedure
  | pool
  deriving DecidableEq

def Prog.allowed (scope : Authority) : {α β : Type} → Prog Store.Op α β → Bool
  | _, _, .prim (.grant ..) | _, _, .prim (.settle _) => false
  | _, _, .prim .publish => decide (scope = .pool)
  | _, _, .seq p q | _, _, .branch p q => p.allowed scope && q.allowed scope
  | _, _, .first p | _, _, .loop _ p | _, _, .call p => p.allowed scope
  | _, _, _ => true

abbrev Prog.internal {α β : Type} (p : Prog Store.Op α β) := p.allowed .procedure

theorem Prog.allowed_of_internal {α β : Type} {p : Prog Store.Op α β}
    (ok : p.internal = true) (scope : Authority) : p.allowed scope = true := by
  induction p with
  | prim op => cases op <;> first | rfl | contradiction
  | seq x y hx hy | branch x y hx hy =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨hx l,hy r⟩
  | loop _ _ h | first _ h | call _ h => exact h ok
  | _ => rfl

end Lorenz

namespace Lorenz.Static
open Store

/-- The input and output measures agree on each intermediate wire.
This evidence is erased. There is only one executable program. -/
inductive Shape : {α β : Type} → (Account α) → (Account β) → Prog Op α β → Prop where
  | skip {i : Account α} : Shape i i .skip
  | tick {i : Account α} : Shape i i (.tick n)
  | prim (op : Op α β) : Shape (inputSize op) (outputSize op) (.prim op)
  | seq {i : Account α} {j : Account β} {k : Account γ} : Shape i j x → Shape j k y → Shape i k (.seq x y)
  | first {i : Account α} {j : Account β} {k : Account γ} : Shape i j x → Shape (pair i k) (pair j k) (.first x)
  | swap {i : Account α} {j : Account β} : Shape (pair i j) (pair j i) .swap
  | unit {i : Account α} : Shape i (pair i unitSize) .unit
  | ununit {i : Account α} : Shape (pair i unitSize) i .ununit
  | dist {i : Account α} {j : Account β} {k : Account γ} : Shape (pair (sum i j) k) (sum (pair i k) (pair j k)) .dist
  | assoc {i : Account α} {j : Account β} {k : Account γ} : Shape (pair (pair i j) k) (pair i (pair j k)) .assoc
  | inl {i : Account α} {j : Account β} : Shape i (sum i j) .inl
  | inr {i : Account α} {j : Account β} : Shape j (sum i j) .inr
  | branch {i : Account α} {j : Account β} {k : Account γ} : Shape i k x → Shape j k y → Shape (sum i j) k (.branch x y)
  | loop {i : Account α} : Shape i i x → Shape i i (.loop n x)
  | call {i : Account α} {j : Account β} : Shape i j x → Shape i j (.call x)

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

structure Estimate where
  growth : Nat
  cost : Nat → Usage

def fixed (u : Usage) : Estimate := ⟨0, fun _ => u⟩

/-- A resize is only attempted if the existing capacity is smaller than
the requested length. This gives a bound independent of spare capacity.
The peak includes the whole new block. The net subtracts the old block. -/
def primitive : {α β : Type} → Op α β → Estimate
  | _, _, .edit e => ⟨0, fun n => .tick (e.price n)⟩
  | _, _, .grant .. => fixed allocate
  | _, _, .settle _ | _, _, .spend _ | _, _, .mergeQuota _ => fixed (release 1)
  | _, _, .splitQuota _ => fixed splitCost
  | _, _, .write => fixed .zero
  | _, _, .request w => ⟨w, fun n =>
      ⟨.ofGate (2+w+n) 0, .ofGate (2*(n+w)) 0, .zero⟩⟩
  | _, _, .newBuffer | _, _, .save _ => fixed allocate
  | _, _, .drop | _, _, .publish | _, _, .release | _, _, .fillSaved => fixed (release 1)
  | _, _, .fill _ | _, _, .cancel => fixed .zero
  | _, _, .trim => fixed (.tick 3)
  | _, _, .testLen _ => fixed (.tick 2)
  | _, _, .gate need give => fixed ⟨.ofGate need (min need give), .zero, .zero⟩
  | _, _, .loanGate base => ⟨0, fun n => ⟨.ofGate (base+n) (base+n), .zero, .zero⟩⟩
  | _, _, .pushWord | _, _, .push _ => ⟨1, fun n =>
      ⟨.ofGate (2+n) 0, ⟨max 1 (2*n), max 1 n⟩, .zero⟩⟩
  | _, _, .reserve 0 => fixed (.tick 2)
  | _, _, .reserve (w+1) => ⟨w+1, fun n =>
      ⟨.ofGate (2+(w+1)+n) 0, ⟨max (n+w+1) (2*(n+w)), max (w+1) (n+w)⟩, .zero⟩⟩

def infer : {α β : Type} → Prog Op α β → Estimate
  | _, _, .skip | _, _, .swap | _, _, .unit | _, _, .ununit
  | _, _, .dist | _, _, .assoc | _, _, .inl | _, _, .inr => fixed .zero
  | _, _, .prim op => primitive op
  | _, _, .tick n => fixed (.tick n)
  | _, _, .seq x y =>
    let a := infer x
    let b := infer y
    ⟨a.growth + b.growth, fun n => (a.cost n).seq (b.cost (n + a.growth))⟩
  | _, _, .first x => infer x
  | _, _, .branch x y =>
    let a := infer x
    let b := infer y
    ⟨max a.growth b.growth, fun n => (a.cost n).join (b.cost n)⟩
  | _, _, .loop visits body =>
    let a := infer body
    ⟨visits * a.growth, fun n => (a.cost (n + (visits - 1)*a.growth)).times visits⟩
  | _, _, .call body =>
    let a := infer body
    ⟨a.growth, fun n => (a.cost n).invoke⟩


def costOf (p : Prog Op α β) : Allowance := ⟨(infer p).growth, offer p,.zero⟩

def Funded (before after : Nat) (actual bound : Demand) : Prop :=
  actual.peak ≤ before + bound.peak ∧ actual.net + after ≤ (before : Int) + bound.net

def Covered (i : Account α) (j : Account β) (a : α) (r : β × Usage) (u : Usage) : Prop :=
  Funded (i.phi a) (j.phi r.1) r.2.steps u.steps ∧
  Funded (i.phi a + i.size a) (j.phi r.1 + j.size r.1) r.2.cells u.cells ∧
  r.2.frames.Le u.frames

/-- A width pays for its logical slots and at most twice that many
extra backing cells plus potential, even when the old block is copied.
The second bound is on the sum across all live arrays. -/
def Growth (i : Account α) (j : Account β) (a : α) (b : β) (g : Nat) : Prop :=
  j.size b ≤ i.size a + g ∧
  j.capacity b + j.phi b ≤ i.capacity a + i.phi a + 2*g

/-- An allowance bounds every concrete execution at a sufficiently large
logical size. A provider may prove a sharper bound than the raw syntax
gives, for example by accounting for the owners returned by a loop.
The two net conditions let a caller safely forget private net changes. -/
structure PriceBound (i : Account α) (j : Account β) (p : Prog Op α β) (u : Allowance) : Prop where
  cells : u.plan.cells.Valid
  frames : u.plan.frames.net ≤ 0
  paid : ∀ a s n, i.size a + u.growAt (i.size a) ≤ n →
    let r := p.run sem a s
    Growth i j a r.1 (u.growAt (i.size a)) ∧ Covered i j a r (u.quote (i.size a) n)

end Lorenz.Static

namespace Lorenz.Named
open Static Store

abbrev Fields := List (String × Kind)
def layout : Fields → Kind
  | [] => .unit
  | (_,k) :: xs => .pair k (layout xs)

abbrev Value (xs : Fields) := (layout xs).denote

structure Bill where
  growth : Nat
  offer : Offer
  debits : List Debit := []
  width : Width := .zero

def Bill.growAt (b : Bill) (s : Nat) := b.growth + b.width.eval s

def Bill.budget (b : Bill) (n : Nat) : Budget :=
  let extra := 3 * b.width.eval n
  ⟨n + b.offer.steps.eval (n + b.growAt n) + extra,
    2*n + b.offer.cells.peak + extra, b.offer.frames.peak⟩

/-- Keep only the public information. In particular, there is no body
available when proving a client against an interface. -/
structure Signature where
  key : String
  params : Fields
  results : Fields
  bill : Bill
  clauses : List Fact.Clause

namespace Signature

abbrev Input (b : Signature) := Value b.params
abbrev Output (b : Signature) := Value b.results

end Signature

/-- A public bill bounds peak cells without exposing the provider's net
change. Reserving the entire peak for a continuation is conservative.
Frames return on every exit. -/
def Bill.allowance (b : Bill) : Allowance :=
  ⟨b.growth, ⟨b.offer.steps, ⟨b.offer.cells.peak, b.offer.cells.peak⟩, ⟨b.offer.frames.peak, 0⟩⟩, b.width⟩

/-- A dispatch, including its frame and all implementation-private calls.
The implementation must establish the advertised facts on every exit. -/
structure Signature.Implementation (b : Signature) where
  code : Prog Op b.Input b.Output
  shaped : Shape (layout b.params).measure (layout b.results).measure code
  priced : PriceBound (layout b.params).measure (layout b.results).measure code b.bill.allowance
  internal : code.internal = true
  facts : ∀ x s, Fact.Satisfies b.clauses ((layout b.params).measure.view x)
    ((layout b.results).measure.view (code.run sem x s).1)
  debited : ∀ x s, let r := code.run sem x s
    Debit.Paid b.bill.debits ((layout b.results).measure.view r.1)
      ((layout b.params).measure.phi x) ((layout b.results).measure.phi r.1) r.2.steps

end Lorenz.Named

namespace Lorenz.Static

/-- Direct procedure imports may be bound independently. Missing bindings
keep the exact code selected at elaboration. -/
structure Providers where
  lookup : (b : Named.Signature) → Option b.Implementation

def Providers.original : Providers := ⟨fun _ => none⟩

end Lorenz.Static
