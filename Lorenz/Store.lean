import Lorenz.Fact
import Lorenz.Loan.Bound
import Lorenz.Core
import Lorenz.Potential

/-!
# Operations on owned storage

A pending run and a saved scalar have different types. Each must be consumed
before the caller can close its context. A mandatory allocation records its
full peak. A fallible reservation instead returns a charged refusal when the
replacement block cannot coexist with the old one.
-/
namespace Lorenz.Store

abbrev Word := BitVec 32
structure Saved where
  value : Word
  deriving Repr, DecidableEq

/-- The resource name is part of the type. Only observations use machine
words. Transfers themselves never wrap, truncate or saturate a request. -/
structure Quota (tag : String) where
  balance : Nat
  deriving Repr, DecidableEq

def Quota.split {tag : String} (q : Quota tag) (n : Nat) :
    Sum (Quota tag × Quota tag) (Quota tag) :=
  if n ≤ q.balance then .inl (⟨q.balance - n⟩, ⟨n⟩) else .inr q

def Quota.merge {tag : String} (q part : Quota tag) : Quota tag :=
  ⟨q.balance + part.balance⟩

end Lorenz.Store

namespace Lorenz.Static
open Store
/-- Logical length drives static inference. Physical cells and held credits
are tracked separately for the conservation theorem. -/
structure Account (α : Type) where
  size : α → Nat
  cells : α → Nat
  held : α → Nat
  phi : α → Nat
  view : α → Fact.Tree
  units : α → String → Nat
  /-- Track empty owners as well. An edit cannot turn a saved cell into a quota. -/
  owners : α → String → Nat
  /-- Cells in backing blocks, excluding fixed owner headers. -/
  capacity : α → Nat
  /-- An owner can retain at most one unit of potential per logical
  slot. This invariant composes through every product and sum. -/
  bounded : ∀ x, phi x ≤ size x

def unitSize : Account Unit :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => .atom 0,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => Nat.le_refl _⟩
def wordSize : Account Word :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun w => .atom w.toNat,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => Nat.le_refl _⟩
def savedSize : Account Saved :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun w => .atom w.value.toNat,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => Nat.le_refl _⟩
def quotaSize (tag : String) : Account (Quota tag) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun q => .atom q.balance,
    fun q k => if tag = k then q.balance else 0,
    fun _ k => if tag = k then 1 else 0, fun _ => 0, fun _ => Nat.le_refl _⟩
/-- A buffer exposes spare space and the initialized words. The numeric
projection of the latter is its length. A pending write adds a width
without changing the initialized prefix. -/
def bufferSize : Account Buffer :=
  ⟨fun b => b.data.length, Buffer.cells, fun _ => 0, fun b => b.stock.phi,
    fun b => .pair (.atom b.spare) (.words b.data), fun _ _ => 0, fun _ _ => 0, Buffer.cap,
    fun b => b.stock.bounded⟩
def pendingSize : Account Pending :=
  ⟨fun p => p.buf.data.length + p.width, fun p => p.buf.cells, Pending.held, fun p => p.stock.phi,
    fun p => .pair (.atom p.width) (bufferSize.view p.buf), fun _ _ => 0, fun _ _ => 0, fun p => p.buf.cap,
    fun p => p.stock.bounded⟩

section
variable {α β : Type}

def pair (i : Account α) (j : Account β) : Account (α × β) :=
  ⟨fun x => i.size x.1 + j.size x.2, fun x => i.cells x.1 + j.cells x.2,
    fun x => i.held x.1 + j.held x.2, fun x => i.phi x.1 + j.phi x.2,
    fun x => .pair (i.view x.1) (j.view x.2), fun x k => i.units x.1 k + j.units x.2 k,
    fun x k => i.owners x.1 k + j.owners x.2 k,
    fun x => i.capacity x.1 + j.capacity x.2, fun x => Nat.add_le_add (i.bounded x.1) (j.bounded x.2)⟩

def sum (i : Account α) (j : Account β) : Account (Sum α β) :=
  ⟨Sum.elim i.size j.size, Sum.elim i.cells j.cells, Sum.elim i.held j.held, Sum.elim i.phi j.phi,
    Sum.elim (fun x => .inl (i.view x)) (fun y => .inr (j.view y)),
    Sum.elim i.units j.units, Sum.elim i.owners j.owners, Sum.elim i.capacity j.capacity,
    fun | .inl x => i.bounded x | .inr y => j.bounded y⟩

end

def free (α : Type) : Account α :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => .atom 0,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => Nat.le_refl _⟩

/-- A closed universe of ownership shapes. Words in a frame are duplicable.
A payload carries the result of a planning pass until the reservation. -/
inductive Kind where
  | unit | word | buffer | pending | saved | writer
  | quota (tag : String)
  | pair (a b : Kind)
  | sum (a b : Kind)
  | sealed (name : String) (repr : Kind)
  deriving DecidableEq, Repr

def Kind.denote : Kind → Type
  | .unit => Unit
  | .word => Word
  | .buffer => Buffer
  | .pending => Pending
  | .saved => Saved
  | .quota tag => Quota tag
  | .writer => Nat → Word
  | .pair a b => a.denote × b.denote
  | .sum a b => Sum a.denote b.denote
  | .sealed _ k => k.denote

def Kind.measure : (k : Kind) → Account k.denote
  | .unit => unitSize
  | .word => wordSize
  | .buffer => bufferSize
  | .pending => pendingSize
  | .saved => savedSize
  | .quota tag => quotaSize tag
  | .writer => free _
  | .pair a b => Static.pair a.measure b.measure
  | .sum a b => Static.sum a.measure b.measure
  | .sealed _ k => k.measure

/-- Quantities conserved by a pure edit. The observed value may change,
so it is deliberately absent from the accounting record. -/
structure Account.Totals where
  size : Nat
  cells : Nat
  held : Nat
  phi : Nat
  units : String → Nat
  owners : String → Nat
  capacity : Nat

def Account.totals (i : Account α) (x : α) : Account.Totals where
  size := i.size x
  cells := i.cells x
  held := i.held x
  phi := i.phi x
  units := i.units x
  owners := i.owners x
  capacity := i.capacity x

/-- A pure, nonallocating edit. Even an external primitive must prove that
every output has the same logical size, storage, capacity, credits and potential.
It must preserve the total balance and owner count for each resource,
including names with zero balance. -/
structure Edit (a b : Kind) where
  apply : a.denote → b.denote
  same : ∀ x, b.measure.totals (apply x) = a.measure.totals x
  price : Nat → Nat
  mono : ∀ {n m}, n ≤ m → price n ≤ price m
  actual : a.denote → Nat
  paid : ∀ x, actual x ≤ price (a.measure.size x)
  formula : Loan.Bound
  agrees : ∀ n, formula.eval n = price n
  /-- Optional short-circuiting evaluator for a tighter concrete step allowance.
  Its only authority is to stop the checker before evaluating an edit. -/
  preflight : Option (a.denote → Nat → Bool) := none
  /-- A metered decision must agree with the reference charge in both
  directions, even for hand-written edits. -/
  preflight_ok : ∀ test, preflight = some test → ∀ x n, test x n = true ↔ actual x ≤ n :=
    by simp
  flow : Fact.Flow := Fact.forget
  describes : ∀ x, Fact.Describes flow (a.measure.view x) (b.measure.view (apply x)) :=
    by intro x; exact Fact.forget_sound _ _

end Lorenz.Static

namespace Lorenz.Store
open Static

inductive Op : Type → Type → Type where
  | edit {a b : Kind} (e : Edit a b) : Op a.denote b.denote
  | grant (tag : String) (n : Nat) : Op Unit (Quota tag)
  | settle (tag : String) : Op (Quota tag) Unit
  | spend (tag : String) : Op (Quota tag) Unit
  | splitQuota (tag : String) :
      Op (Quota tag × Word) (Sum (Quota tag × Quota tag) (Quota tag))
  | mergeQuota (tag : String) : Op (Quota tag × Quota tag) (Quota tag)
  | pushWord : Op (Buffer × Word) Buffer
  | request (limit : Nat) : Op (Buffer × Word) (Sum Pending Buffer)
  | write : Op (Pending × (Nat → Word)) Buffer
  | newBuffer : Op Unit Buffer
  | drop : Op Buffer Unit
  /-- Release a buffer and include it in the pool's ordered results. -/
  | publish : Op Buffer Unit
  | push (x : Word) : Op Buffer Buffer
  | trim : Op Buffer Buffer
  | testLen (n : Nat) : Op Buffer (Sum Buffer Buffer)
  | reserve (width : Nat) : Op Buffer (Sum Pending Buffer)
  | fill (x : Word) : Op Pending Buffer
  | cancel : Op Pending Buffer
  | save (x : Word) : Op Unit Saved
  | fillSaved : Op (Pending × Saved) Buffer
  | release : Op Saved Unit
  | gate (need give : Nat) : Op Buffer Buffer
  | loanGate (base : Nat) : Op Buffer Buffer

def push (b : Buffer) (x : Word) : Buffer × Usage :=
  if h : b.data.length < b.cap then
    (⟨b.data ++ [x], b.cap, by simp; omega⟩, .tick 1)
  else
    let c := max 1 (2*b.cap)
    have := b.fits
    (⟨b.data ++ [x], c, by simp [c]; omega⟩,
      ⟨.ofGate (2 + b.data.length) 0, .ofGate c b.cap, .zero⟩)

def trim (b : Buffer) : Buffer :=
  ⟨b.data.dropLast, b.cap, by have := b.fits; simp; omega⟩

def allocate : Usage := ⟨.ofGate 1 0, .ofGate 1 0, .zero⟩
def release (n : Nat) : Usage := ⟨.ofGate 1 0, .ofGate 0 n, .zero⟩

/-- Compare first. Only success allocates a second live owner. -/
def splitCost : Usage := ⟨.ofGate 2 0, .ofGate 1 0, .zero⟩

def write (p : Pending) (f : Nat → Word) : Buffer :=
  ⟨p.buf.data ++ (List.range p.width).map f, p.buf.cap, by simpa using p.room⟩

def sem : Sem Op
  | _, _, .edit e, x, _ => (e.apply x, .tick (e.actual x))
  | _, _, .grant _ n, (), _ => (⟨n⟩, allocate)
  | _, _, .settle _, _, _ | _, _, .spend _, _, _ => ((), release 1)
  | _, _, .splitQuota _, (q,w), _ =>
    (q.split w.toNat, if w.toNat ≤ q.balance then splitCost else .tick 1)
  | _, _, .mergeQuota _, (q,part), _ => (q.merge part, release 1)
  | _, _, .pushWord, (b,x), _ => push b x
  | _, _, .request limit, (b,x), s =>
    let w := min x.toNat limit
    (b.reserve w s, b.reserveUsage w s)
  | _, _, .write, (p, f), _ => (write p f, .zero)
  | _, _, .newBuffer, (), _ => (.empty, allocate)
  | _, _, .drop, b, _ | _, _, .publish, b, _ => ((), release b.cells)
  | _, _, .push x, b, _ => push b x
  | _, _, .trim, b, _ => (trim b, .tick 3)
  | _, _, .testLen n, b, _ => (if b.data.length = n then .inl b else .inr b, .tick 2)
  | _, _, .reserve w, b, s => (b.reserve w s, b.reserveUsage w s)
  | _, _, .fill x, p, _ => (p.finish x, p.finishUsage)
  | _, _, .cancel, p, _ => (p.cancel, p.cancelUsage)
  | _, _, .save x, (), _ => (⟨x⟩, allocate)
  | _, _, .fillSaved, (p, x), _ => (p.finish x.value, release 1)
  | _, _, .release, _, _ => ((), release 1)
  | _, _, .loanGate base, b, _ =>
    let n := base + (if b.spare == 0 then b.data.length else 0)
    (b, ⟨.ofGate n n, .zero, .zero⟩)
  | _, _, .gate need give, b, _ =>
    (b, ⟨.ofGate need (min need give), .zero, .zero⟩)

theorem valid {α β} (op : Op α β) (a : α) (s : Nat) : (sem op a s).2.Valid := by
  cases op
  case splitQuota => simp only [sem]; split <;> simp [splitCost, Usage.Valid, Usage.tick]
  case request => exact Buffer.reserve_valid ..
  case pushWord => simp only [sem, push]; split <;> simp [Usage.Valid, Usage.tick]
  case reserve => exact Buffer.reserve_valid ..
  case push => simp only [sem, push]; split <;> simp [Usage.Valid, Usage.tick]
  all_goals simp [sem, allocate, release, Pending.cancelUsage, Pending.finishUsage, Usage.Valid,
    Usage.zero, Usage.tick]

end Lorenz.Store
