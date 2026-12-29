import Lorenz.Strength
import Lorenz.Core

/-!
# Checking an arithmetic progression of owner observations

One visit from the initial facts proposes a change for each field.
For a charge of two, check again with an arbitrary input x + 2 and require
output x. Each changing field gets an independent variable bounded by
the proposed segment. The first visit is already checked. The second
pass covers every remaining visit under all storage choices.
The observed first step by itself is never a proof of a future charge.
-/
namespace Lorenz.Fact

/-- With n visits left and i completed, a numeric leaf describes
base + n * debit + i * credit, exactly or as a lower bound. An array
with unknown contents can still have a predictable length. Fixed fields
keep their original facts, including known sequence identities. -/
inductive Progression where
  | fixed (m : Mark)
  | amount (base debit credit : Nat) (precise : Bool)
  /-- A declining lower bound with a constant ceiling. -/
  | between (base debit ceiling : Nat)
  | words (length : Progression) (content : Option Sequence)
  | pair (a b : Progression)
  | inl (a : Progression)
  | inr (b : Progression)

namespace Progression

/-- Stop a segment when the next debit might not fit. A later segment
can start from these residuals and take a different branch. -/
def visits (count : Nat) : Mark → Mark → Nat
  | .atom x _, .atom y _ =>
    if y.floor < x.floor then min count (x.floor / (x.floor - y.floor)) else count
  | .words a _, .words b _ => visits count a b
  | .pair a b, .pair c d => min (visits count a c) (visits count b d)
  | .inl a, .inl b | .inr a, .inr b => visits count a b
  | _, _ => count

/-- If repeated growth would exceed the exact word limit, propose a
length progression and try an independent invariant for repeated
content. A shorter run can keep the individual words for a later use. -/
private def outgrows (count : Nat) : Mark → Mark → Bool
  | .atom a _, .atom b _ =>
    a.floor < b.floor && Sequence.limit < a.floor + count * (b.floor - a.floor)
  | _, _ => false

def propose (count : Nat) : Mark → Mark → Progression
  | .atom x xs, .atom y _ =>
    if x.floor = y.floor then .fixed (.atom x xs)
    else .amount (x.floor - count * (x.floor-y.floor)) (x.floor-y.floor) (y.floor-x.floor)
      (!xs.isEmpty)
  | .words a src, .words b dst =>
    if src = dst then .words (propose count a b) src
    else if outgrows count a b then .words (propose count a b) (Sequence.period dst)
    else .fixed (.words a src)
  | .pair a b, .pair c d => .pair (propose count a c) (propose count b d)
  | .inl a, .inl b => .inl (propose count a b)
  | .inr a, .inr b => .inr (propose count a b)
  | m, _ => .fixed m

def state (n i : Nat) : Progression → Tree
  | .fixed _ => .atom 0
  | .amount _ d c _ => .atom (n*d + i*c)
  | .between _ d _ => .atom (n*d)
  | .words a _ => state n i a
  | .pair a b => .pair (state n i a) (state n i b)
  | .inl a => .inl (state n i a)
  | .inr b => .inr (state n i b)

/-- Preserve the distinction between an exact amount and a changing
lower bound, such as spare capacity after a resize. -/
def quantity (precise : Bool) (t : Term) : Mark :=
  .atom t.amount (if precise then [t] else [])

def atStep (n i : Nat) : Progression → Mark
  | .fixed m => m
  | .amount b d c precise => quantity precise (.lit (b + n*d + i*c))
  | .between b d hi => .atom (.lit (b + n*d)) [.lit hi]
  | .words a src => .words (atStep n i a) src
  | .pair a b => .pair (atStep n i a) (atStep n i b)
  | .inl a => .inl (atStep n i a)
  | .inr b => .inr (atStep n i b)

/-- The first visit has already happened. From the second visit
on, the largest debit still to come is (count-1)*d. Adding a literal
ceiling allows a size to be read safely by a word guard. Only an
exact observation can justify this upper bound. -/
private def entry (precise : Bool) (t : Term) (bound : Nat) : Mark :=
  .atom t.amount (if precise then [t, .lit bound] else [])

def gate (count : Nat) (after : Bool) : Progression → Path → Mark
  | .fixed m, _ => m.inFirst
  | .amount b d c precise, path =>
    if after then quantity precise (.ref path 0 (b+c))
    else entry precise (.ref path 0 (b+d)) (b + (count-1)*d + count*c)
  | .between b d hi, path => .atom (.ref path 0 (if after then b else b+d)) [.lit hi]
  | .words a src, path => .words (gate count after a path) (src.map Sequence.inFirst)
  | .pair a b, path => .pair (gate count after a (path ++ [.fst])) (gate count after b (path ++ [.snd]))
  | .inl a, path => .inl (gate count after a (path ++ [.inl]))
  | .inr b, path => .inr (gate count after b (path ++ [.inr]))

private theorem quantity_iff {x y : Tree} {t u : Term} (precise : Bool) (a : Tree)
    (same : t.eval x = u.eval y) :
    Holds x (quantity precise t) a ↔ Holds y (quantity precise u) a := by
  cases a <;> cases precise <;> simp [quantity,Holds,same]

private theorem entry_iff {x y : Tree} {t u : Term} {bound : Nat} (precise : Bool) (a : Tree)
    (same : t.eval x = u.eval y) (fits : u.eval y ≤ bound) :
    Holds x (entry precise t bound) a ↔ Holds y (quantity precise u) a := by
  cases a <;> cases precise <;> simp [quantity,entry,Holds,Term.eval] at * <;> omega

theorem gate_iff (p : Progression) (root extra y : Tree) (path : Path) (n i count : Nat)
    (dn : n+1 ≤ count-1) (ci : i ≤ count)
    (place : ∀ q, (root.pair extra).get (path ++ q) = (p.state n i).get q) (after : Bool) :
    Holds (.pair root extra) (p.gate count after path) y ↔
      Holds root (p.atStep (if after then n else n+1) (if after then i+1 else i)) y := by
  induction p generalizing path y with
  | fixed m => exact m.inFirst_iff root extra y
  | amount b d c precise =>
    have pos := place []
    simp only [List.append_nil,state,Tree.get] at pos
    cases after <;> simp only [atStep, gate, Bool.false_eq_true, ite_false, ite_true]
    · apply entry_iff
      · simp [Term.eval, pos, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
      · exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right d dn) _)
          (Nat.mul_le_mul_right c ci)
    · apply quantity_iff
      simp [Term.eval, pos, Nat.succ_mul, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm]
  | between b d hi =>
    have pos := place []
    simp only [List.append_nil,state,Tree.get] at pos
    cases after <;> cases y <;> simp [atStep,gate,Holds,pos,Term.eval,Nat.succ_mul] <;> omega
  | words a src ih =>
    cases y <;> simp [gate,atStep,Holds,Tracks,Option.map_eq_some_iff,fun v => ih v path place]
  | pair a b ha hb =>
    have left := fun y => ha y (path := path ++ [.fst]) (fun q => by
      simpa [state,Tree.get] using place (.fst :: q))
    have right := fun y => hb y (path := path ++ [.snd]) (fun q => by
      simpa [state,Tree.get] using place (.snd :: q))
    cases y <;> simp [gate,atStep,Holds,left,right]
  | inl a ha =>
    have left := fun y => ha y (path := path ++ [.inl]) (fun q => by
      simpa [state,Tree.get] using place (.inl :: q))
    cases y <;> simp [gate,atStep,Holds,left]
  | inr b hb =>
    have right := fun y => hb y (path := path ++ [.inr]) (fun q => by
      simpa [state,Tree.get] using place (.inr :: q))
    cases y <;> simp [gate,atStep,Holds,right]

/-- Merging exits can leave a single interval that still allows
both a debit and no change. A compulsory progression would lose the
original residue. Keep this case for the optional payment check. -/
def variableDebit : Mark → Mark → Bool
  | .atom x xs, .atom y ys =>
    decide (y.floor < x.floor) && xs.contains (.lit x.floor) && ys.contains (.lit x.floor)
  | .pair a b, .pair c d => variableDebit a c || variableDebit b d
  | .inl a, .inl b | .inr a, .inr b => variableDebit a b
  | _, _ => false

inductive Prediction where
  | inconclusive
  | shorter (limit : Nat)
  | proved (taken : Nat) (out : Mark)

/-- One visit gives a checked successor. Use a longer segment only if
the successor fits a progression and the symbolic check validates
every subsequent visit. On a change of shape, keep just the one visit. -/
def predict (body : Flow) (count : Nat) (m : Mark) : Prediction :=
  match body m with
  | [next] =>
    let k := visits count m next
    let p := propose k m next
    if variableDebit m next then .inconclusive
    else if 0 < count ∧ (k ≤ 1 ∨ next.entails (p.atStep (k-1) 1) ≠ true) then .proved 1 next
    else if 1 < k ∧ k ≤ count ∧
        (body (p.gate k false [.snd])).all (·.entails (p.gate k true [.snd])) then
      .proved k (p.atStep 0 k)
    else if k ≥ 4 then .shorter (k/2)
    else .inconclusive
  | _ => .inconclusive

private theorem follows {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    (p : Progression) (k : Nat)
    (checked : (body (p.gate k false [.snd])).all (·.entails (p.gate k true [.snd])) = true)
    (n i : Nat) (done : 1 ≤ i) (total : i + n = k)
    (a : α) (s : Nat) {root : Tree} (start : Holds root (p.atStep n i) (view a)) :
    Holds root (p.atStep 0 k) (view (Prog.iter step n a s).1) := by
  induction n generalizing i a s with
  | zero => rw [← total]; exact start
  | succ n ih =>
    have valid := fun y => p.gate_iff root (p.state n i) y [.snd] n i k
      (by omega) (by omega) (fun _ => rfl)
    obtain ⟨out,mem,holds⟩ := ok a s _ _ ((valid _ false).mpr start)
    have next := (valid _ true).mp (holds.of_entails (List.all_eq_true.mp checked _ mem))
    rw [Prog.iter]
    exact ih (i+1) (by omega) (by omega) (step a s).1 ((step a s).2.cells.remaining s) next

theorem predict_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    (count : Nat) (a : α) (s : Nat) {root : Tree} {m out : Mark}
    {k : Nat} (start : Holds root m (view a)) (yes : predict body count m = .proved k out) :
    0 < k ∧ k ≤ count ∧ Holds root out (view (Prog.iter step k a s).1) := by
  simp only [predict] at yes
  split at yes <;> try contradiction
  rename_i next first
  obtain ⟨o,mem,h⟩ := ok a s root m start
  rw [first,List.mem_singleton] at mem
  subst o
  split at yes <;> try contradiction
  split at yes
  · rename_i single
    cases yes
    exact ⟨Nat.zero_lt_succ _,single.1,h⟩
  rename_i more
  split at yes
  case isFalse => split at yes <;> contradiction
  rename_i certified
  obtain ⟨long,le,pass⟩ := certified
  have stronger : next.entails ((propose (visits count m next) m next).atStep
      (visits count m next - 1) 1) = true := by
    exact Decidable.byContradiction fun ne => more ⟨by omega,.inr ne⟩
  have initial := h.of_entails stronger
  cases yes
  refine ⟨by omega,le,?_⟩
  have run := follows view step body ok _ _ pass _ 1 (by decide) (by omega)
    (step a s).1 ((step a s).2.cells.remaining s) initial
  generalize visits count m next = v at *
  cases v with
  | zero => omega
  | succ n => exact run

end Progression
end Lorenz.Fact
