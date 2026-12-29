import Lorenz.Period

/-!
# Comparing descriptions of a value

A proved visit may retain extra information about an observation.
The loop proof only needs the facts requested by its next step.
Shared facts hold on either input. Tightened facts require both.
-/
namespace Lorenz.Fact

/-- A sufficient test for implication at a common root. -/
def Mark.entails : Mark → Mark → Bool
  | _, .unknown => true
  | .atom t us, .atom v ws => v.le t && ws.all fun w => us.any fun u => u.le w
  | .words a p, .words b q => a.entails b && (q.isNone || p == q || Sequence.period p == q)
  | .pair a b, .pair c d => a.entails c && b.entails d
  | .inl a, .inl b | .inr a, .inr b => a.entails b
  | a, b => decide (a = b)

theorem Holds.of_entails {root x : Tree} {a b : Mark} (ok : Holds root a x)
    (yes : a.entails b = true) : Holds root b x := by
  fun_induction Mark.entails a b generalizing x
  case case1 => trivial
  case case2 =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨Nat.le_trans (Amount.le_sound lo root) ok.1, fun w mem => ?_⟩
    obtain ⟨u,hu,le⟩ := List.any_eq_true.mp (List.all_eq_true.mp hi w mem)
    exact Nat.le_trans (ok.2 u hu) (Term.le_sound le root)
  case case3 ih =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨ih ok.1 a, ?_⟩
    rcases Bool.or_eq_true_iff.mp b with left | pattern
    · rcases Bool.or_eq_true_iff.mp left with no | same
      · rw [Option.isNone_iff_eq_none.mp no]
        exact untracked _ _
      · rw [← beq_iff_eq.mp same]
        exact ok.2
    · rw [← beq_iff_eq.mp pattern]
      exact ok.2.period
  case case4 left right =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨left ok.1 a,right ok.2 b⟩
  case case5 ih | case6 ih =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    exact ih ok yes
  case case7 => exact of_decide_eq_true yes ▸ ok

/-- When the alternative paths will share a continuation, keep the
weaker comparable lower bound or the smaller floor. Try each known
ceiling that follows from both observations. -/
private def interval : Mark → Mark → Mark
  | .atom a xs, .atom b ys =>
    let lo := if a.le b then a else if b.le a then b else .lit (min a.floor b.floor)
    let ceilings := (xs.filter fun x => ys.any (·.le x)) ++ (ys.filter fun y => xs.any (·.le y))
    .atom lo (Upper.cap ceilings)
  | _, _ => .unknown

private def agree (ranges : Bool) (a b : Mark) : Mark :=
  if a = b then a
  else if ranges then
    let guess := interval a b
    if a.entails guess && b.entails guess then guess else .unknown
  else .unknown

private theorem agree_ok (ranges : Bool) {root x : Tree} {a b : Mark}
    (h : Holds root a x ∨ Holds root b x) : Holds root (agree ranges a b) x := by
  simp only [agree]
  split
  · subst_vars
    exact h.elim id id
  split <;> try trivial
  split <;> try trivial
  rename_i checked
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp checked
  exact h.elim (·.of_entails l) (·.of_entails r)

/-- For invariant guesses, retain only observations unchanged across
every input. When joining alternatives once, also retain intervals. -/
def Mark.common (ranges : Bool) : Mark → Mark → Mark
  | .pair a b, .pair c d => .pair (common ranges a c) (common ranges b d)
  | .inl a, .inl b => .inl (common ranges a b)
  | .inr a, .inr b => .inr (common ranges a b)
  | .words m p, .words n q => .words (common ranges m n) (if p = q then p else none)
  | a, b => agree ranges a b

theorem Mark.common_ok {ranges : Bool} {root x : Tree} {a b : Mark}
    (h : Holds root a x ∨ Holds root b x) : Holds root (Mark.common ranges a b) x := by
  fun_induction Mark.common ranges a b generalizing x
  case case1 left right =>
    cases x <;> simp only [Holds, or_self] at * <;> try contradiction
    exact ⟨left (h.imp And.left And.left),right (h.imp And.right And.right)⟩
  case case2 ih | case3 ih =>
    cases x <;> simp only [Holds, or_self] at * <;> try contradiction
    exact ih h
  case case4 ih =>
    cases x <;> simp only [Holds, or_self] at * <;> try contradiction
    refine ⟨ih (h.imp And.left And.left),?_⟩
    split
    · subst_vars
      exact h.elim And.right And.right
    · exact untracked _ _
  case case5 => exact agree_ok _ h

/-- A single candidate covering a family of possible observations. -/
def Mark.shared (ms : List Mark) (ranges : Bool := false) : Mark :=
  match ms with
  | [] => .unknown
  | m :: rest => rest.foldl (Mark.common ranges) m

private theorem common_fold {ranges : Bool} {root x : Tree} {m : Mark} {ms : List Mark} {first : Mark}
    (ok : Holds root first x ∨ m ∈ ms ∧ Holds root m x) :
    Holds root (ms.foldl (Mark.common ranges) first) x := by
  induction ms generalizing first with
  | nil => simpa using ok
  | cons a ms ih =>
    apply ih
    rcases ok with h | ⟨mem,h⟩
    · exact .inl (Mark.common_ok (.inl h))
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl (Mark.common_ok (.inr h))
    · exact .inr ⟨rest,h⟩

theorem Mark.shared_ok {ranges : Bool} {root x : Tree} {m : Mark} {ms : List Mark}
    (mem : m ∈ ms) (h : Holds root m x) : Holds root (Mark.shared ms ranges) x := by
  cases ms with
  | nil => contradiction
  | cons head tail =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact common_fold (m := m) (.inl h)
    · exact common_fold (.inr ⟨rest,h⟩)

/-- Retain bounds established by either check on the same exit. -/
def Mark.tighten : Mark → Mark → Mark
  | .pair a b, .pair c d => .pair (a.tighten c) (b.tighten d)
  | .inl a, .inl b => .inl (a.tighten b)
  | .inr a, .inr b => .inr (a.tighten b)
  | .atom a xs, .atom b ys => .atom (a.join b) (Upper.cap (xs ++ ys))
  | .words a p, .words b q => .words (a.tighten b) (p.or q)
  | .unknown, b => b
  | a, _ => a

theorem Holds.tighten {root x : Tree} {a b : Mark} (h : Holds root a x)
    (j : Holds root b x) : Holds root (a.tighten b) x := by
  fun_induction Mark.tighten a b generalizing x
  case case1 left right =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    exact ⟨left h.1 j.1,right h.2 j.2⟩
  case case2 ih | case3 ih =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    exact ih h j
  case case4 =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    refine ⟨?_,fun u mem => ?_⟩
    · rw [Amount.eval_join]
      exact Nat.max_le.mpr ⟨h.1,j.1⟩
    · exact (List.mem_append.mp (Upper.mem_cap mem)).elim (h.2 u) (j.2 u)
  case case5 a p b q ih =>
    cases x <;> simp only [Holds] at * <;> try contradiction
    refine ⟨ih h.1 j.1,?_⟩
    cases p
    · exact j.2
    · exact h.2
  case case6 => exact j
  case case7 => exact h

end Lorenz.Fact
