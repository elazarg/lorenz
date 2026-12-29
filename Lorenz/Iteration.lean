import Lorenz.Flow
import Lorenz.OptionalStep
import Lorenz.Change

/-!
# Bounded iteration of owner facts

One pass maps every possible entry shape through the body. Equal outcomes
are merged before continuing. A stable set covers all remaining visits.
Losing a fact can widen the set of possible exits.
-/
namespace Lorenz.Fact

namespace Analysis

private def advance (body : Analysis) (weight slice : Nat) (ms : List Mark) : List Mark :=
  (across body weight slice ms).eraseDups

/-- Divide the allowance evenly if that funds every known alternative.
Otherwise try to fund at least two possible outcomes now so the next
state can justify an invariant. Never exceed the remaining allowance. -/
private def slice (count weight fuel : Nat) (ms : List Mark) : Nat :=
  let per := fuel / count
  if weight * max 1 ms.length ≤ per then per
  else min fuel (max 1 (weight * max 2 ms.length))

private theorem slice_bound (count weight fuel : Nat) (ms : List Mark) :
    slice count weight fuel ms ≤ fuel := by
  simp only [slice]
  split
  · exact Nat.div_le_self ..
  · exact Nat.min_le_left ..

/-- When unrolling would exhaust the allowance, reserve enough for a
final pass from a candidate invariant. Agreement between visited states
is insufficient. All successors of the candidate must still match it. -/
private def widen (body : Analysis) (weight fuel : Nat) (ms : List Mark) : List Mark :=
  let guess := Mark.shared ms
  if (advance body weight fuel [guess]).all (·.entails guess) then
    [guess]
  else [.unknown]

/-- Was a known field forgotten on this visit? Existing unknowns do
not warrant a retry. -/
private def lost : Mark → Mark → Bool
  | .unknown, _ => false
  | _, .unknown => true
  | .pair a b, .pair c d => lost a c || lost b d
  | .inl a, .inl b | .inr a, .inr b | .words a _, .words b _ => lost a b
  | _, _ => false

/-- Two nested choices can return up to four different results.
If one alternative entered and a field was lost, retry once at four
weights when possible. Charge both attempts against the allowance. -/
private def visit (body : Analysis) (count weight fuel : Nat) (ms : List Mark) : Nat × List Mark :=
  let pay := slice count weight fuel ms
  let next := advance body weight pay ms
  let left := fuel-pay
  if pay < 4*weight ∧ 4*weight ≤ left ∧ ms.length = 1 ∧ next.any (lost (ms.headD .unknown)) then
    (left - 4*weight, advance body weight (4*weight) ms)
  else (left,next)

private theorem visit_spec (body : Analysis) (count weight fuel : Nat) (ms : List Mark) :
    ∃ pay, (visit body count weight fuel ms).1 + pay ≤ fuel ∧
      (visit body count weight fuel ms).2 = advance body weight pay ms := by
  have := slice_bound count weight fuel ms
  simp only [visit]
  split
  · exact ⟨4*weight,by omega,rfl⟩
  · exact ⟨_,by omega,rfl⟩

/-- If an exit was completely unknown it already covered every
alternative. The independent rate proof can stand on its own. -/
private def tighten (bound : Mark) (exits : List Mark) : List Mark :=
  if .unknown ∈ exits then [bound] else exits.map (·.tighten bound)

/-- Count possible payments from known grants and bound changes to
symbolic observations separately. Each proof sees only its own share
of the analysis work. The result retains facts established by either. -/
private def rates (body : Analysis) (weight fuel count : Nat) (ms next : List Mark) : Nat × Mark :=
  let a := Progression.optional (body (2*weight)) (4*weight) fuel count ms next
  let b := Change.infer (body (4*weight)) weight a.1 count ms next
  (b.1, a.2.tighten b.2)

private theorem rates_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (weight fuel count : Nat) (a : α) (s : Nat)
    {root : Tree} {m : Mark} {ms : List Mark} (next : List Mark)
    (mem : m ∈ ms) (start : Holds root m (view a)) :
    Holds root (rates body weight fuel count ms next).2 (view (Prog.iter step count a s).1) := by
  exact (Progression.optional_sound view step _ (ok (2*weight)) (4*weight)
    fuel count a s next mem start).tighten
      (Change.infer_sound view step _ (ok (4*weight)) weight _ count a s next mem start)

private def passes (body : Analysis) (weight : Nat) : Nat → Nat → List Mark → List Mark
  | 0, _, ms => ms
  | _+1, 0, _ => [.unknown]
  | n+1, f+1, ms =>
    let run := visit body (n+1) weight (f+1) ms
    let left := run.1
    let next := run.2
    if next = ms then ms
    else if n * weight > left ∧ left < 3 * weight then widen body weight left (ms ++ next)
    else
      let trial := rates body weight left (n+1) ms next
      if trial.2 = .unknown then passes body weight n trial.1 next
      else tighten trial.2 (passes body weight n trial.1 next)

/-- Spend at most two passes at double weight per proposal. A single
transient visit uses only the first pass. A guard may change within
the proposed segment. A shorter proposal can prove a prefix, but no
visit is skipped until it passes the same universal check. -/
private def segments (body : Analysis) (weight : Nat) :
    Nat → Nat → Nat → Nat → Mark → List Mark
  | 0, count, _, fuel, m => passes body weight count fuel [m]
  | k+1, count, limit, fuel, m =>
    -- A change of guard can expose both outcomes of two choices.
    -- Try a segment when four weights per visit would not fit.
    -- With only one proposal left, prefer a funded ordinary pass
    -- to a possible transient with no chance to check its successor.
    if count * (4 * weight) ≤ fuel ∨ (k = 0 ∧ count * weight ≤ fuel) then
      passes body weight count fuel [m]
    else
      match Progression.predict (body (2 * weight)) (min count limit) m with
      | .inconclusive => passes body weight count (fuel - 4 * weight) [m]
      | .shorter next => segments body weight k count next (fuel - 4 * weight) m
      | .proved taken out =>
        let paid := if taken = 1 then 2 * weight else 4 * weight
        segments body weight k (count - taken) (count - taken) (fuel - paid) out

def segmentLimit (weight fuel : Nat) := fuel / (8 * weight)

/-- Even charging two full probes per segment leaves at least half
the allowance for iteration and invariant checks. -/
theorem segmentLimit_bound (weight fuel : Nat) :
    2 * (segmentLimit weight fuel * (4 * weight)) ≤ fuel := by
  rw [Nat.mul_left_comm, ← Nat.mul_assoc 2 4]
  exact Nat.div_mul_le_self _ _

def loop (count weight : Nat) (body : Analysis) : Analysis := fun fuel m =>
  segments body weight (segmentLimit weight fuel) count count fuel m

private theorem advance_sound {root x y : Tree} {m : Mark} {ms : List Mark} {body : Analysis}
    (ok : ∀ n, Describes (body n) x y) (weight slice : Nat) (mem : m ∈ ms) (holds : Holds root m x) :
    ∃ o ∈ advance body weight slice ms, Holds root o y := by
  obtain ⟨out,seen,valid⟩ := across_sound ok weight slice mem holds
  exact ⟨out,List.mem_eraseDups.mpr seen,valid⟩

/-- A fixed point describes every remaining visit, even when the
available storage changes and a different branch executes. -/
private theorem invariant_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (root : Tree) (count : Nat) (a : α) (s : Nat)
    {m : Mark} {ms : List Mark} {weight pay : Nat}
    (invariant : ∀ o ∈ advance body weight pay ms, ∀ y, Holds root o y →
      ∃ r ∈ ms, Holds root r y)
    (mem : m ∈ ms) (holds : Holds root m (view a)) :
    ∃ o ∈ ms, Holds root o (view (Prog.iter step count a s).1) := by
  induction count generalizing a s m with
  | zero => exact ⟨m,mem,holds⟩
  | succ n ih =>
    obtain ⟨out,seen,valid⟩ := advance_sound (fun k => ok k a s) weight pay mem holds
    obtain ⟨r,mem',ok'⟩ := invariant out seen _ valid
    exact ih (step a s).1 ((step a s).2.cells.remaining s) mem' ok'

private theorem widen_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (root : Tree) (count weight fuel : Nat) (a : α) (s : Nat)
    {m : Mark} {ms : List Mark} (mem : m ∈ ms) (holds : Holds root m (view a)) :
    ∃ o ∈ widen body weight fuel ms, Holds root o (view (Prog.iter step count a s).1) := by
  simp only [widen]
  split
  · rename_i checked
    apply invariant_sound view step body ok root count a s (weight := weight) (pay := fuel) ?_
      (List.mem_singleton_self _) (Mark.shared_ok mem holds)
    intro o seen y valid
    exact ⟨_,List.mem_singleton_self _,valid.of_entails (List.all_eq_true.mp checked _ seen)⟩
  · exact ⟨.unknown,List.mem_singleton_self _,trivial⟩

private theorem passes_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (root : Tree) (count weight fuel : Nat) (a : α) (s : Nat)
    {m : Mark} {ms : List Mark} (mem : m ∈ ms) (holds : Holds root m (view a)) :
    ∃ o ∈ passes body weight count fuel ms, Holds root o (view (Prog.iter step count a s).1) := by
  induction count generalizing a s m ms fuel with
  | zero => exact ⟨m,mem,holds⟩
  | succ n ih =>
    cases fuel with
    | zero => exact ⟨.unknown,List.mem_singleton_self _,trivial⟩
    | succ f =>
      let run := visit body (n+1) weight (f+1) ms
      obtain ⟨pay,_,seen⟩ := visit_spec body (n+1) weight (f+1) ms
      simp only [passes,seen]
      split
      · rename_i stable
        apply invariant_sound view step body ok root (n+1) a s (weight := weight) (pay := pay) ?_ mem holds
        exact fun o seen _ valid => ⟨o,stable ▸ seen,valid⟩
      split
      · exact widen_sound view step body ok root (n+1) weight run.1 a s
          (List.mem_append_left _ mem) holds
      · obtain ⟨out,seen,valid⟩ := advance_sound (fun k => ok k a s) weight pay mem holds
        let next := advance body weight pay ms
        let trial := rates body weight run.1 (n+1) ms next
        obtain ⟨out',found,last⟩ := ih trial.1 _ ((step a s).2.cells.remaining s) seen valid
        split
        · exact ⟨_,found,last⟩
        · have bound := rates_sound view step body ok weight run.1 (n+1) a s next mem holds
          unfold tighten
          split
          · exact ⟨_,List.mem_singleton_self _,bound⟩
          · exact ⟨_, List.mem_map.mpr ⟨_,found,rfl⟩, last.tighten bound⟩

/-- The suffix starts at the free-cell count left by the individual
visits, which can differ from applying the aggregate charge to an
unfunded input. The transfer law holds at every such count. -/
private theorem suffix {α : Type} (step : α → Nat → α × Usage)
    (k n : Nat) (a : α) (s : Nat) :
    ∃ t, (Prog.iter step (k+n) a s).1 =
      (Prog.iter step n (Prog.iter step k a s).1 t).1 := by
  induction k generalizing a s with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨s,rfl⟩
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (step a s).1 ((step a s).2.cells.remaining s)

private theorem segments_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (weight k count limit fuel : Nat) (a : α) (s : Nat) :
    Describes (segments body weight k count limit fuel) (view a) (view (Prog.iter step count a s).1) := by
  intro root m h
  induction k generalizing m count limit fuel a s with
  | zero => exact passes_sound view step body ok root count weight _ a s (List.mem_singleton_self _) h
  | succ k ih =>
    simp only [segments]
    split
    · exact passes_sound view step body ok root count weight _ a s (List.mem_singleton_self _) h
    split
    · exact passes_sound view step body ok root count weight _ a s (List.mem_singleton_self _) h
    · exact ih _ _ _ _ _ _ h
    · rename_i taken out checked
      obtain ⟨_,fits,valid⟩ := Progression.predict_sound view step _ (ok _) _ a s h checked
      have le := Nat.le_trans fits (Nat.min_le_left count limit)
      obtain ⟨t,eq⟩ := suffix step taken (count - taken) a s
      rw [Nat.add_sub_of_le le] at eq
      rw [eq]
      exact ih _ _ _ _ t _ valid

theorem loop_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (count weight fuel : Nat) (a : α) (s : Nat) :
    Describes (loop count weight body fuel) (view a) (view (Prog.iter step count a s).1) :=
  segments_sound view step body ok weight _ count count fuel a s

end Analysis
end Lorenz.Fact
