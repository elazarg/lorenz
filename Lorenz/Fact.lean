import Lorenz.Amount
import Lorenz.Sort

/-!
# Observable amounts on linear owners

A concrete observation has the shape of the owner's products and sums.
Leaves carry an amount or a sequence of initialized words. A sequence
has a length and may retain ordered inputs and an exact suffix. A mark describes
one possible shape using symbolic facts rooted in that input.
Unknown parts are always safe to forget. A list represents alternatives.
-/
namespace Lorenz.Fact

/-- The amount remaining after consuming up to `take` and returning `give`.
Keeping both tracks the floor at zero as well as the net change. -/
inductive Term where
  | lit (n : Nat)
  | ref (path : Path) (take : Nat := 0) (give : Nat := 0)
  deriving Repr, DecidableEq

inductive Direction where
  | lower
  | upper
  deriving Repr, DecidableEq

def Direction.op : Direction → String
  | .lower => ">="
  | .upper => "<="

def Direction.holds : Direction → Nat → Nat → Prop
  | .lower, t, n => t ≤ n
  | .upper, t, n => n ≤ t

structure Guard where
  path : Path
  threshold : Term
  label : String
  direction : Direction
  input : String
  deriving Repr, DecidableEq

inductive Bound where
  | tag
  | exclude
  | contents (source : Path) (suffix : List Term := []) (more : List Path := [])
  | lower (t : Term)
  | upper (t : Term)
  deriving Repr, DecidableEq

structure Clause where
  path : Path
  bound : Bound
  result : String
  input : String
  guards : List Guard := []
  deriving Repr, DecidableEq

private def Term.text (input : String) : Term → String
  | .lit n => toString n
  | .ref _ take give =>
    let debit := if take == 0 then "" else s!" - {take}"
    let credit := if give == 0 then "" else s!" + {give}"
    s!"{input}{debit}{credit}"

/-- Paths determine the semantics. Result and input labels preserve the
published API independently of the formatting used in diagnostics. -/
def Clause.text (c : Clause) : String :=
  match c.bound with
  | .tag => c.result
  | .exclude => "!" ++ c.result
  | .contents .. => s!"{c.result} == {c.input}"
  | .lower t => s!"{c.result} >= {t.text c.input}"
  | .upper t => s!"{c.result} <= {t.text c.input}"

def Guard.text (g : Guard) : String := s!"{g.label} {g.direction.op} {g.threshold.text g.input}"

def Clause.describe (c : Clause) : String :=
  if c.guards.isEmpty then c.text
  else c.text ++ " when " ++ String.intercalate " && " (c.guards.map Guard.text)

def Term.eval (root : Tree) : Term → Nat
  | .lit n => n
  | .ref p take give => root.get p - take + give

/-- A guard list is a conjunction. Both terms observe the entry tree.
Separate clauses promising the same tag express alternatives. -/
def Guard.Met (gs : List Guard) (x : Tree) : Prop :=
  ∀ g ∈ gs, g.direction.holds (g.threshold.eval x) (x.get g.path)

def Term.amount : Term → Amount
  | .lit n => .lit n
  | .ref p take give => .ref p take give

@[simp] theorem Term.eval_amount (t : Term) (root : Tree) :
    t.amount.eval root = t.eval root := by
  cases t <;> simp [amount, eval]

def Term.le (a b : Term) : Bool := a.amount.le b.amount

@[simp] theorem Term.le_refl (a : Term) : a.le a = true := Amount.le_refl _

theorem Term.le_sound {a b : Term} (ok : a.le b = true) (root : Tree) :
    a.eval root ≤ b.eval root := by
  simpa only [eval_amount] using Amount.le_sound (x := a.amount) (y := b.amount) ok root

/-- A single upper bound remains a single term under substitution. -/
def Term.shift (t : Term) (take give : Nat) : Term :=
  match t with
  | .lit n => .lit (n - take + give)
  | .ref p a b =>
    let g := (Demand.ofGate a b).seq (.ofGate take give)
    .ref p g.peak (g.remaining g.peak)

@[simp] theorem Term.eval_shift (root : Tree) (t : Term) (take give : Nat) :
    (t.shift take give).eval root = t.eval root - take + give := by
  cases t with
  | lit => rfl
  | ref p a b =>
    rw [← eval_amount, shift, amount, ← Amount.shift_ref, Amount.eval_shift, Amount.eval_ref]
    rfl

namespace Upper

def limit : Nat := 128

/-- A strictly stronger term comes first. Break ties by input path to
make the retained facts independent of the order in the source. -/
private def before : Term → Term → Bool
  | .lit x, .lit y | .lit x, .ref _ _ y => decide (x ≤ y)
  | .ref _ _ x, .lit y => decide (x < y)
  | .ref p a x, .ref q b y =>
    if x != y then x < y else if a != b then b < a else (compare p q).isLE

/-- Each pass keeps one ceiling and removes every consequence of it.
Only independent bounds count against the limit. -/
private def select : Nat → List Term → List Term
  | 0, _ | _, [] => []
  | n+1, t :: ts => t :: select n (ts.filter fun u => !t.le u)

def cap (xs : List Term) : List Term :=
  select limit (stableSort xs before)

private theorem mem_select {n : Nat} {xs : List Term} {t : Term} (h : t ∈ select n xs) :
    t ∈ xs := by
  induction n generalizing xs with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rcases List.mem_cons.mp h with rfl | rest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp (ih rest)).1

theorem mem_cap {xs : List Term} {t : Term} (h : t ∈ cap xs) : t ∈ xs := by
  rw [cap, stableSort_eq] at h
  exact List.mem_mergeSort.mp (mem_select h)

private theorem length_select (n : Nat) (xs : List Term) : (select n xs).length ≤ n := by
  induction n generalizing xs with
  | zero => exact Nat.le_refl _
  | succ n ih => cases xs <;> simp [select, ih]

theorem length_cap (xs : List Term) : (cap xs).length ≤ limit := length_select _ _

private theorem covers_select {n : Nat} {xs : List Term} {t : Term}
    (room : (select n xs).length < n) (mem : t ∈ xs) :
    ∃ u ∈ select n xs, u.le t = true := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      by_cases h : x.le t = true
      · exact ⟨x, List.mem_cons_self, h⟩
      have rest : t ∈ xs := (List.mem_cons.mp mem).resolve_left (fun eq => h (by simp [eq]))
      obtain ⟨u, hu, yes⟩ := ih (Nat.lt_of_succ_lt_succ room)
        (List.mem_filter.mpr ⟨rest, by simp [h]⟩)
      exact ⟨u, List.mem_cons_of_mem _ hu, yes⟩

/-- Outside the cutoff, every original bound follows from a retained one. -/
theorem covers_cap {xs : List Term} {t : Term}
    (room : (cap xs).length < limit) (mem : t ∈ xs) :
    ∃ u ∈ cap xs, u.le t = true := by
  rw [cap, stableSort_eq] at room ⊢
  exact covers_select room (List.mem_mergeSort.mpr mem)

end Upper

/-- A base is a concatenation of inputs or some number of copies of a block.
Copies of the empty block describe precisely the empty buffer. -/
inductive Origin where
  | input (source : Path) (more : List Path := [])
  | copies (block : List Term)
  deriving Repr, DecidableEq

/-- A bounded exact suffix, following the indicated base. Length is
tracked independently, so the number of copies can remain symbolic. -/
structure Sequence where
  source : Origin
  suffix : List Term := []
  deriving Repr, DecidableEq

def Sequence.limit := 64

def evalWords (root : Tree) (ts : List Term) : List (BitVec 32) :=
  ts.map fun t => BitVec.ofNat 32 (t.eval root)

/-- A tracked term stands for a word without any unrecorded wrapping.
This lets a subsequent pop recover the same numerical value. -/
def fitsWords (root : Tree) (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.eval root < 2^32

def copiesOf {α : Type} (xs : List α) (n : Nat) : List α :=
  (List.replicate n xs).flatten

@[simp] theorem copiesOf_nil {α : Type} (n : Nat) : copiesOf ([] : List α) n = [] := by
  induction n <;> simp_all [copiesOf,List.replicate_succ]

/-- A nonempty chain of input sequences, in order. Every referenced
path has to exist even when its contribution is empty. -/
def Sequence.inputs (root : Tree) (xs : List (BitVec 32)) (p : Path) : List Path → Prop
  | [] => locate root p = some (.words xs)
  | q :: qs => ∃ ys zs, locate root p = some (.words ys) ∧
      inputs root zs q qs ∧ xs = ys ++ zs

@[simp] theorem Sequence.inputs_nil (root : Tree) (xs : List (BitVec 32)) (p : Path) :
    inputs root xs p [] ↔ locate root p = some (.words xs) := Iff.rfl

def Sequence.start (root : Tree) (xs : List (BitVec 32)) : Origin → Prop
  | .input p ps => inputs root xs p ps
  | .copies ts => fitsWords root ts ∧ ∃ n, xs = copiesOf (evalWords root ts) n

def Sequence.matchesAt (s : Sequence) (root v : Tree) : Prop :=
  ∃ xs, start root xs s.source ∧
    v = .words (xs ++ evalWords root s.suffix) ∧ fitsWords root s.suffix

inductive Mark where
  | unknown
  | atom (t : Amount) (uppers : List Term)
  /-- A successful variable debit witnesses an exact sum. No recursive
  chain of symbolic expressions is retained across iterations. -/
  | difference (base debit : Term)
  | words (size : Mark) (origin : Option Sequence)
  | pair (a b : Mark)
  | inl (x : Mark)
  | inr (x : Mark)
  deriving Repr, DecidableEq

def Mark.known (t : Term) : Mark := .atom t.amount [t]

/-- A known origin denotes the entire initialized sequence, including order.
There is no claim about allocation identity, capacity or uninitialized cells. -/
def Tracks (root : Tree) (origin : Option Sequence) (xs : List (BitVec 32)) : Prop :=
  ∀ s, origin = some s → s.matchesAt root (.words xs)

def Holds (root : Tree) : Mark → Tree → Prop
  | .unknown, _ => True
  | .atom t us, .atom n => t.eval root ≤ n ∧ (∀ u ∈ us, n ≤ u.eval root)
  | .difference base debit, .atom n => n + debit.eval root = base.eval root
  | .words len src, .words xs => Holds root len (.atom xs.length) ∧ Tracks root src xs
  | .pair x y, .pair a b => Holds root x a ∧ Holds root y b
  | .inl x, .inl a | .inr x, .inr a => Holds root x a
  | _, _ => False

def Term.inFirst : Term → Term
  | .lit n => .lit n
  | .ref p a b => .ref (.fst :: p) a b

@[simp] theorem Term.eval_inFirst (t : Term) (root extra : Tree) :
    t.inFirst.eval (.pair root extra) = t.eval root := by
  cases t <;> rfl

def Origin.inFirst : Origin → Origin
  | .input p ps => .input (.fst :: p) (ps.map (.fst :: ·))
  | .copies ts => .copies (ts.map Term.inFirst)

def Sequence.inFirst (s : Sequence) : Sequence :=
  ⟨s.source.inFirst,s.suffix.map Term.inFirst⟩

@[simp] theorem Sequence.inputs_inFirst (root extra : Tree) (xs : List (BitVec 32))
    (p : Path) (ps : List Path) :
    inputs (.pair root extra) xs (.fst :: p) (ps.map (.fst :: ·)) ↔ inputs root xs p ps := by
  induction ps generalizing p xs with
  | nil => rfl
  | cons q qs ih => simp [inputs,locate,ih]

@[simp] theorem Sequence.matchesAt_inFirst (s : Sequence) (root extra v : Tree) :
    s.inFirst.matchesAt (.pair root extra) v ↔ s.matchesAt root v := by
  rcases s with ⟨⟨p,ps⟩|block, ts⟩ <;>
    simp [inFirst,Origin.inFirst,matchesAt,start,evalWords,fitsWords,Function.comp_def]

/-- Keep the old references, including sequence origins and differences,
separate from the fresh variables used to check a loop. -/
def Mark.inFirst : Mark → Mark
  | .unknown => .unknown
  | .atom lo hi => .atom lo.inFirst (hi.map Term.inFirst)
  | .difference b d => .difference b.inFirst d.inFirst
  | .words m p => .words m.inFirst (p.map Sequence.inFirst)
  | .pair l r => .pair l.inFirst r.inFirst
  | .inl m => .inl m.inFirst
  | .inr m => .inr m.inFirst

theorem Mark.inFirst_iff (m : Mark) (root extra y : Tree) :
    Holds (.pair root extra) m.inFirst y ↔ Holds root m y := by
  induction m generalizing y <;> cases y <;>
    simp [inFirst,Holds,Tracks,Option.map_eq_some_iff, *]

theorem known_ok {root : Tree} {n : Nat} {t : Term} (h : t.eval root = n) :
    Holds root (Mark.known t) (.atom n) := by
  simp [Mark.known, Holds, h]

def Mark.fst : Mark → Mark
  | .pair a _ => a
  | _ => .unknown

def Mark.snd : Mark → Mark
  | .pair _ b => b
  | _ => .unknown

variable {root x a b : Tree} {m : Mark}

theorem Holds.fst (h : Holds root m (.pair a b)) : Holds root m.fst a := by
  cases m <;> simp [Holds,Mark.fst] at *; exact h.1

theorem Holds.snd (h : Holds root m (.pair a b)) : Holds root m.snd b := by
  cases m <;> simp [Holds,Mark.snd] at *; exact h.2

def Mark.size : Mark → Mark
  | .words len _ => len
  | _ => .unknown

def Mark.origin : Mark → Option Sequence
  | .words _ src => src
  | _ => none

theorem Holds.size {xs} (h : Holds root m (.words xs)) :
    Holds root m.size (.atom xs.length) := by
  cases m <;> simp [Holds, Mark.size] at *; exact h.1

theorem Holds.origin {xs} (h : Holds root m (.words xs)) :
    Tracks root m.origin xs := by
  cases m <;> simp [Holds, Mark.origin, Tracks] at *; exact h.2

theorem untracked (root : Tree) (xs : List (BitVec 32)) : Tracks root none xs :=
  fun _ h => by contradiction

abbrev Flow := Mark → List Mark

def Describes (f : Flow) (x y : Tree) : Prop :=
  ∀ root m, Holds root m x → ∃ out ∈ f m, Holds root out y

def forget : Flow := fun _ => [.unknown]

theorem forget_sound (x y : Tree) : Describes forget x y :=
  fun _ _ _ => ⟨.unknown,by simp [forget],by simp [Holds]⟩

/-- Exceeding the alternative limit discards precision, never a possible exit. -/
def cap (ms : List Mark) : List Mark :=
  if ms.length ≤ 128 then ms else [.unknown]

theorem mem_cap {ms : List Mark} (mem : m ∈ ms) (ok : Holds root m x) :
    ∃ o ∈ cap ms, Holds root o x := by
  unfold cap
  split
  · exact ⟨m,mem,ok⟩
  · exact ⟨.unknown,by simp,by simp [Holds]⟩

end Lorenz.Fact
