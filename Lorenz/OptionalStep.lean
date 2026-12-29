import Lorenz.Progression

/-!
# A rate that may be skipped

The same progression can index payments instead of visits. Check
both allowed transitions at arbitrary inputs and storage sizes, and
check the endpoint separately if exhaustion can precede the last visit.
-/
namespace Lorenz.Fact.Progression

/-- Forget everything except exact decreases. The proof must work even
if an unrelated field, such as the array whose growth can be refused,
has any value at all. -/
private def decreases : Progression → Progression
  | .amount b d _ true => if d > 0 then .amount b d 0 true else .fixed .unknown
  | .pair a b => .pair a.decreases b.decreases
  | .inl a => .inl a.decreases
  | .inr a => .inr a.decreases
  | _ => .fixed .unknown

private def active : Progression → Bool
  | .amount .. => true
  | .pair a b => a.active || b.active
  | .inl a | .inr a => a.active
  | _ => false

/-- Classify each observable debit separately. A common change on
every sampled exit suggests an exact rate. For a variable change,
keep the original ceiling and try the largest observed debit as a
bound. Unknown neighbours must be allowed to change arbitrarily. -/
private def together (k : Nat) : Mark → List Mark → Progression
  | .atom x (_ :: _), ys =>
    let d := ys.foldl (fun best y => match y with
      | .atom a _ => max best (x.floor - a.floor)
      | _ => best) 0
    if d = 0 then .fixed .unknown
    else if ys.all (·.entails (.known (.lit (x.floor - d)))) then
      .amount (x.floor - k*d) d 0 true
    else .between (x.floor - k*d) d x.floor
  | .pair a b, ys => .pair (together k a (ys.map Mark.fst)) (together k b (ys.map Mark.snd))
  | .inl a, ys => .inl (together k a (ys.filterMap fun | .inl b => some b | _ => none))
  | .inr a, ys => .inr (together k a (ys.filterMap fun | .inr b => some b | _ => none))
  | _, _ => .fixed .unknown

/-- The index counts visits if one field must change. Otherwise it
counts payments, with a no-op allowed on every visit. A sample only
suggests which fields and rates to check. -/
private def plan (count : Nat) (m : Mark) (next : List Mark) : Nat × Progression × Bool :=
  let k := next.foldl (fun n out => visits n m out) count
  let p := together k m next
  if p.active then (k,p,false)
  else
    let rate := next.findSome? fun out =>
      let n := visits count m out
      let q := (propose n m out).decreases
      if q.active then some (n,q) else none
    let (n,q) := rate.getD (count, .fixed (Mark.shared (m :: next)))
    (n,q,true)

def candidate (count : Nat) (ms next : List Mark) : Option (Nat × Progression × Bool) := do
  let [m] := ms | none
  let true := decide (1 < next.length) || variableDebit m (next.headD .unknown) | none
  let (k,p,maySkip) := plan count m next
  if k ≤ count ∧ m.entails (p.atStep k 0) then some (k,p,maySkip) else none

private def envelope (k : Nat) : Progression → Mark
  | .fixed m => m
  | .amount b d c exactAmount =>
    .atom (.lit b) (if exactAmount then [.lit (b + k*d + k*c)] else [])
  | .between b _ hi => .atom (.lit b) [.lit hi]
  | .words a src => .words (a.envelope k) src
  | .pair a b => .pair (a.envelope k) (b.envelope k)
  | .inl a => .inl (a.envelope k)
  | .inr a => .inr (a.envelope k)

private theorem enclosed (p : Progression) {k n i : Nat} (total : n+i = k) {x root : Tree}
    (h : Holds root (p.atStep n i) x) : Holds root (p.envelope k) x := by
  induction p generalizing x with
  | fixed => exact h
  | amount b d c exactAmount =>
    have hd := Nat.mul_le_mul_right d (show n ≤ k by omega)
    have hc := Nat.mul_le_mul_right c (show i ≤ k by omega)
    cases exactAmount <;> cases x <;> simp [atStep,quantity,envelope,Holds,Term.eval] at * <;> omega
  | between b d hi =>
    cases x <;> simp [atStep,envelope,Holds,Term.eval] at * <;> omega
  | words a src ih =>
    cases x <;> simp only [envelope,atStep,Holds] at * <;> try contradiction
    exact ⟨ih h.1,h.2⟩
  | pair a b left right =>
    cases x <;> simp only [envelope,atStep,Holds] at * <;> try contradiction
    exact ⟨left h.1,right h.2⟩
  | inl _ ih | inr _ ih =>
    cases x <;> simp only [envelope,atStep,Holds] at * <;> try contradiction
    exact ih h

/-- Before the first visit, k decreases are still possible. Using
k+1 includes the initial amount in the symbolic input window. -/
private def followsOrStays (p : Progression) (k : Nat) (maySkip : Bool) (body : Flow) : Bool :=
  let before := p.gate (k+1) false [.snd]
  let after := p.gate (k+1) true [.snd]
  (body before).all fun out => out.entails after || (maySkip && out.entails before)

private def stable (p : Progression) (k : Nat) (body : Flow) : Bool :=
  let last := p.atStep 0 k
  (body last).all (·.entails last)

private def result (p : Progression) (k : Nat) (maySkip : Bool) :=
  if maySkip then p.envelope k else p.atStep 0 k

private theorem boundVisits {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    (p : Progression) (k : Nat) (maySkip : Bool) (checked : p.followsOrStays k maySkip body = true)
    (count n i : Nat) (total : n+i = k) (fits : maySkip = true ∨ n ≤ count)
    (endOk : count ≤ n ∨ p.stable k body = true)
    (a : α) (s : Nat) {root : Tree} (start : Holds root (p.atStep n i) (view a)) :
    Holds root (p.result k maySkip) (view (Prog.iter step count a s).1) := by
  induction count generalizing n i a s with
  | zero =>
    simp only [result]
    split
    · exact p.enclosed total start
    · rename_i required
      have : n = 0 := Nat.eq_zero_of_le_zero (fits.resolve_left required)
      subst n
      simp only [Nat.zero_add] at total
      subst i
      exact start
  | succ count ih =>
    rw [Prog.iter]
    cases n with
    | zero =>
      have done := endOk.resolve_left (by omega)
      simp only [Nat.zero_add] at total
      subst i
      obtain ⟨o,mem,valid⟩ := ok a s _ _ start
      exact ih 0 k (Nat.zero_add _) (.inr (Nat.zero_le _)) (.inr done) _ _ (valid.of_entails (List.all_eq_true.mp done o mem))
    | succ n =>
      have check := fun y => p.gate_iff root (p.state n i) y [.snd] n i (k+1)
        (by omega) (by omega) (fun _ => rfl)
      obtain ⟨o,mem,valid⟩ := ok a s _ _ ((check _ false).mpr start)
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked o mem) with advance | skip
      · have next := (check _ true).mp (valid.of_entails advance)
        exact ih n (i+1) (by omega) (fits.imp_right fun h => by omega) (endOk.imp_left fun h => by omega) _ _ next
      · obtain ⟨allowed,same⟩ := Bool.and_eq_true_iff.mp skip
        have next := (check _ false).mp (valid.of_entails same)
        exact ih (n+1) i total (.inl allowed) (endOk.imp_left fun h => by omega) _ _ next

/-- The proposal uses existing observations. Charge for two additional
passes only when there is a candidate and enough analysis work left. -/
def optional (body : Flow) (cost fuel count : Nat) (ms next : List Mark) : Nat × Mark :=
  if cost ≤ fuel then
    match candidate count ms next with
    | none => (fuel,.unknown)
    | some (k,p,maySkip) =>
      let claim := if p.followsOrStays k maySkip body ∧ (count ≤ k ∨ p.stable k body) then
        p.result k maySkip else .unknown
      (fuel-cost,claim)
  else (fuel,.unknown)

theorem optional_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    (cost fuel count : Nat) (a : α) (s : Nat)
    {root : Tree} {m : Mark} {ms : List Mark} (next : List Mark)
    (mem : m ∈ ms) (start : Holds root m (view a)) :
    Holds root (optional body cost fuel count ms next).2 (view (Prog.iter step count a s).1) := by
  simp only [optional]
  split <;> try trivial
  split <;> try trivial
  rename_i k p maySkip chosen
  split <;> try trivial
  rename_i passed
  obtain ⟨checked,stop⟩ := passed
  simp only [candidate] at chosen
  split at chosen <;> try contradiction
  rw [List.mem_singleton] at mem
  subst m
  split at chosen <;> try contradiction
  split at chosen <;> try contradiction
  rename_i fits
  cases chosen
  exact boundVisits view step body ok _ _ _ checked count _ 0 rfl (.inr fits.1) stop a s
    (start.of_entails fits.2)

end Lorenz.Fact.Progression
