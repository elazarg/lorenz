import Lorenz.Post.Shape
import Lorenz.Sequence

/-!
# Publishing owner postconditions

The exported flow depends only on the output kind and declared clauses.
For each output leaf, substitute the caller's knowledge of the inputs into
the declared bounds. Eliminate alternatives ruled out by exit tags or
contradictory bounds. No implementation flow is needed by a caller.
-/
namespace Lorenz.Fact
open Static (Kind)

namespace Post

/-- Substitution composes the declared shift with the caller's lower bound.
The result keeps at most one residual per input observation. -/
def resolve (input : Mark) : Term → Amount
  | .lit n => .lit n
  | .ref p take give => (lower (inspect input p)).shift take give

theorem resolve_sound {root x : Tree} {m : Mark} (ok : Holds root m x) (t : Term) :
    (resolve m t).eval root ≤ t.eval x := by
  cases t with
  | lit => exact Nat.le_refl _
  | ref p take give =>
    rw [resolve, Amount.eval_shift, Term.eval]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right (lower_sound ok p) take) give

/-- Each known upper bound remains valid after the same monotone shift.
An unbounded input supplies no upper bound, even after subtraction. -/
def resolveUpper (input : Mark) : Term → List Term
  | .lit n => [.lit n]
  | .ref p take give => (uppers (inspect input p)).map (·.shift take give)

theorem resolveUpper_sound {root x : Tree} {m : Mark} (ok : Holds root m x) (t : Term)
    {u : Term} (mem : u ∈ resolveUpper m t) : t.eval x ≤ u.eval root := by
  cases t with
  | lit n =>
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_refl _
  | ref p take give =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
    rw [Term.eval_shift, Term.eval]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right (upper_sound ok p hs) take) give

/-- A conditional promise is available only where the caller can prove
its entry threshold from the argument it is actually supplying. -/
def active (input : Mark) (c : Clause) : Bool :=
  c.guards.all fun g =>
    let r := inspect input g.path
    match g.direction with
    | .lower => (resolveUpper input g.threshold).any fun u => u.amount.le (lower r)
    | .upper => (uppers r).any fun u => u.amount.le (resolve input g.threshold)

theorem active_sound {root x : Tree} {m : Mark} {c : Clause}
    (ok : Holds root m x) (yes : active m c = true) : Guard.Met c.guards x := by
  intro g hg
  have found := List.all_eq_true.mp yes g hg
  cases e : g.direction <;> simp only [e, Direction.holds] at found ⊢
  · obtain ⟨u,mem,le⟩ := List.any_eq_true.mp found
    have h := Amount.le_sound le root
    rw [Term.eval_amount] at h
    exact Nat.le_trans (resolveUpper_sound ok g.threshold mem) (Nat.le_trans h (lower_sound ok g.path))
  · obtain ⟨u,mem,le⟩ := List.any_eq_true.mp found
    have h := Amount.le_sound le root
    rw [Term.eval_amount] at h
    exact Nat.le_trans (upper_sound ok g.path mem) (Nat.le_trans h (resolve_sound ok g.threshold))

/-- The length of a single input and a suffix fits in one term. -/
private def termAt (dir : Direction) (p : Path) (c : Clause) : Option Term :=
  if c.path = p then
    match c.bound, dir with
    | .contents src ts [], _ => some (.ref src 0 ts.length)
    | .lower t, .lower | .upper t, .upper => some t
    | _, _ => none
  else none

private theorem termAt_sound {dir : Direction} {p : Path} {c : Clause} {x y v : Tree} {t : Term}
    (ok : c.Guarantee x y) (here : locate y p = some v) (yes : termAt dir p c = some t) :
    dir.holds (t.eval x) (v.get []) := by
  unfold termAt at yes
  split at yes
  · rename_i eq
    simp only [Clause.Guarantee, eq] at ok
    cases h : c.bound <;> rw [h] at ok yes
    case contents src ts ps =>
      obtain ⟨xs,base,rfl,_⟩ := ok _ here
      cases ps with
      | nil =>
        change locate x src = some (.words xs) at base
        cases dir <;> cases yes <;>
          simp [Direction.holds, Term.eval, locate_get base, Tree.get, evalWords]
      | cons => cases dir <;> contradiction
    all_goals cases dir <;> simp [here, locate_get here, Direction.holds] at ok yes ⊢ <;> try contradiction
    all_goals subst t; exact ok
  · contradiction

private def inputSize (m : Mark) (p : Path) : Mark :=
  let r := inspect m p
  .atom (lower r) (uppers r)

/-- A concatenation adds each input length and the suffix length. The
ordinary interval addition retains every lower contribution and shifts
upper bounds only when the remaining contribution has a ceiling. -/
private def lengths (m : Mark) (extra : Nat) (p : Path) : List Path → Mark
  | [] => Static.Transfer.changeBy (inputSize m p) 0 extra extra
  | q :: qs => Static.Transfer.add (inputSize m p) (lengths m extra q qs)

private theorem lengths_sound {root x : Tree} {m : Mark} {p : Path} {ps : List Path}
    {xs : List (BitVec 32)} (ok : Holds root m x) (sat : Sequence.inputs x xs p ps) (extra : Nat) :
    Holds root (lengths m extra p ps) (.atom (xs.length + extra)) := by
  have one {q : Path} {ys : List (BitVec 32)} (h : locate x q = some (.words ys)) :
      Holds root (inputSize m q) (.atom ys.length) := by
    have size := bounds_sound ok q
    rw [locate_get h] at size
    exact size
  induction ps generalizing p xs with
  | nil => exact Static.Transfer.changeBy_ok (one sat) 0 extra extra (by simp) (by simp)
  | cons q qs ih =>
    obtain ⟨ys,zs,src,rest,rfl⟩ := sat
    rw [List.length_append,Nat.add_assoc]
    exact Static.Transfer.add_ok (one src) (ih rest)

private def combined (input : Mark) (p : Path) (c : Clause) : Option Mark :=
  match c.bound with
  | .contents src ts (q :: qs) =>
    if c.path = p then some (lengths input ts.length src (q :: qs)) else none
  | _ => none

private theorem combined_sound {root x y v : Tree} {m n : Mark} {p : Path} {c : Clause}
    (ok : Holds root m x) (sat : c.Guarantee x y) (here : locate y p = some v)
    (yes : combined m p c = some n) : Holds root n (.atom (v.get [])) := by
  unfold combined at yes
  split at yes <;> try contradiction
  rename_i src ts q qs h
  split at yes <;> try contradiction
  rename_i eq
  cases yes
  simp only [Clause.Guarantee,h,eq] at sat
  obtain ⟨xs,base,rfl,_⟩ := sat _ here
  simpa [Tree.get,evalWords] using lengths_sound ok base ts.length

/-- Combine the guarantees on each output leaf after rebasing them onto
the caller's input. The result keeps the floor and all independent references. -/
def amount (input : Mark) (p : Path) : List Clause → Amount
  | [] => .lit 0
  | c :: cs =>
    let rest := amount input p cs
    match termAt .lower p c with
    | some t => rest.join (resolve input t)
    | none =>
      match combined input p c with
      | some n => rest.join (Static.Transfer.lower n)
      | none => rest

theorem amount_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (v : Tree) (here : locate y p = some v) :
    (amount m p cs).eval root ≤ v.get [] := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have rest := ih (fun d hd => sat d (List.mem_cons_of_mem _ hd))
    simp only [amount]
    split
    · rename_i t yes
      rw [Amount.eval_join]
      exact Nat.max_le.mpr ⟨rest, Nat.le_trans (resolve_sound ok t)
        (termAt_sound (sat c List.mem_cons_self) here yes)⟩
    · split
      · rename_i n yes
        rw [Amount.eval_join]
        exact Nat.max_le.mpr ⟨rest, Static.Transfer.lower_ok
          (combined_sound ok (sat c List.mem_cons_self) here yes)⟩
      · exact rest

private def ceilings (p : Path) (cs : List Clause) : List Term :=
  cs.filterMap (termAt .upper p)

/-- Discard implied declarations before expanding the caller's observations.
Subtraction may collapse distinct observations into the same bound. -/
def upperCandidates (input : Mark) (ts : List Term) : List Term :=
  (Upper.cap ts).flatMap fun t => Upper.cap (resolveUpper input t)

theorem length_upperCandidates (input : Mark) (ts : List Term) :
    (upperCandidates input ts).length ≤ Upper.limit * Upper.limit := by
  have bound (xs : List Term) :
      (xs.flatMap fun t => Upper.cap (resolveUpper input t)).length ≤ xs.length * Upper.limit := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := Upper.length_cap (resolveUpper input x)
      omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_right _ (Upper.length_cap ts))

/-- Different declared inputs can refer to the same caller observation. -/
def upperBounds (input : Mark) (p : Path) (cs : List Clause) : List Term :=
  let sums := (cs.filterMap (combined input p)).flatMap Static.Transfer.uppers
  Upper.cap (upperCandidates input (ceilings p cs) ++ sums)

theorem upperBounds_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (v : Tree) (here : locate y p = some v) :
    ∀ u ∈ upperBounds m p cs, v.get [] ≤ u.eval root := by
  intro u hu
  rcases List.mem_append.mp (Upper.mem_cap hu) with single | many
  · obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp single
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp (Upper.mem_cap ht)
    exact Nat.le_trans (termAt_sound (sat c hc) here eq) (resolveUpper_sound ok _ (Upper.mem_cap mem))
  · obtain ⟨n, hn, mem⟩ := List.mem_flatMap.mp many
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hn
    exact Static.Transfer.uppers_ok (combined_sound ok (sat c hc) here eq) u mem

/-- A word in a suffix must be known exactly. The usual numerical
substitution supplies both inequalities for the same value. -/
private def resolveExact (input : Mark) (t : Term) : Option Term :=
  (resolveUpper input t).find? fun u => u.amount.le (resolve input t)

private theorem resolveExact_sound {root x : Tree} {m : Mark} {t u : Term}
    (ok : Holds root m x) (eq : resolveExact m t = some u) : u.eval root = t.eval x := by
  unfold resolveExact at eq
  have upper := resolveUpper_sound ok t (List.mem_of_find?_eq_some eq)
  have found := List.find?_some eq
  have lower := Amount.le_sound found root
  rw [Term.eval_amount] at lower
  exact Nat.le_antisymm (Nat.le_trans lower (resolve_sound ok t)) upper

private theorem resolveWords_sound {root x : Tree} {m : Mark} {ts us : List Term}
    (ok : Holds root m x) (eq : ts.mapM (resolveExact m) = some us)
    (valid : fitsWords x ts) : evalWords root us = evalWords x ts ∧ fitsWords root us := by
  induction ts generalizing us with
  | nil => simp [List.mapM_nil] at eq; cases eq; simp [evalWords,fitsWords]
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at eq
    obtain ⟨u,head,rest,found,rfl⟩ := eq
    obtain ⟨data,fits⟩ := ih found (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    have bound := valid t List.mem_cons_self
    simp [evalWords] at data
    simp [fitsWords] at fits
    simp [evalWords,resolveExact_sound ok head,data,fitsWords,bound]
    exact fits

/-- Substitute every input path in declaration order. Joining from the
right lets the final input carry a suffix of its own. -/
private def sources (input : Mark) (p : Path) : List Path → Option Sequence
  | [] => origin (inspect input p)
  | q :: qs => Sequence.join (origin (inspect input p)) (sources input q qs)

private theorem sources_sound {root x : Tree} {m : Mark} {p : Path} {ps : List Path}
    {xs : List (BitVec 32)} (ok : Holds root m x) (sat : Sequence.inputs x xs p ps) :
    Tracks root (sources m p ps) xs := by
  have one {q : Path} {ys : List (BitVec 32)} (src : locate x q = some (.words ys)) :
      Tracks root (origin (inspect m q)) ys := by
    intro s known
    obtain ⟨ws,here,orig⟩ := origin_sound ok known
    exact Option.some.inj (here.symm.trans src) ▸ orig
  induction ps generalizing p xs with
  | nil => exact one sat
  | cons q qs ih =>
    obtain ⟨ys,zs,src,rest,rfl⟩ := sat
    exact (one src).join (ih rest)

private def substitute (input : Mark) (q : Path) (qs : List Path) (ts : List Term) :
    Option Sequence := do
  let us ← ts.mapM (resolveExact input)
  Sequence.extend (sources input q qs) us

private theorem substitute_sound {root x : Tree} {m : Mark} {q : Path} {qs : List Path}
    {ts : List Term} {xs : List (BitVec 32)} (ok : Holds root m x)
    (sat : (Sequence.mk (.input q qs) ts).matchesAt x (.words xs)) :
    Tracks root (substitute m q qs ts) xs := by
  obtain ⟨ys,src,data,valid⟩ := sat
  cases words : ts.mapM (resolveExact m) with
  | none => simp [substitute,words,Tracks]
  | some us =>
    obtain ⟨valEq,fits⟩ := resolveWords_sound ok words valid
    have extended := (sources_sound ok src).extend fits
    rw [valEq] at extended
    simpa only [substitute,words,Option.bind_eq_bind,Option.bind_some,Tree.words.inj data]
      using extended

/-- Rebase the public sequence equality onto the caller's original input.
A result that only promises the right length has no known origin. -/
def rebase (input : Mark) (p : Path) : List Clause → Option Sequence
  | [] => none
  | c :: cs =>
    match c.bound with
    | .contents q ts qs => if c.path = p then substitute input q qs ts else rebase input p cs
    | _ => rebase input p cs

theorem rebase_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (xs) (here : locate y p = some (.words xs)) :
    Tracks root (rebase m p cs) xs := by
  induction cs with
  | nil => exact untracked _ _
  | cons c cs ih =>
    have rest := ih (fun d hd => sat d (List.mem_cons_of_mem _ hd))
    simp only [rebase]
    split
    · rename_i q ts qs h
      split
      · rename_i yes
        have assertion := sat c List.mem_cons_self
        simp only [Clause.Guarantee, h, yes] at assertion
        exact substitute_sound ok (assertion _ here)
      · exact rest
    · exact rest

def leaf (input : Mark) (cs : List Clause) : Leaves :=
  ⟨fun p => .atom (amount input p cs) (upperBounds input p cs), fun p => rebase input p cs⟩

/-- A reached leaf cannot have an upper bound strictly below its lower
bound for every root. Compare the successor so equal bounds, crossing
symbolic bounds and unknown subtrees all remain possible. -/
def possible : Mark → Bool
  | .unknown | .difference .. => true
  | .atom lo us => us.all fun u => !(u.amount.shift 0 1).le lo
  | .words m _ | .inl m | .inr m => possible m
  | .pair a b => possible a && possible b

theorem possible_sound {root x : Tree} {m : Mark} (ok : Holds root m x) :
    possible m = true := by
  induction m generalizing x with
  | unknown | difference => rfl
  | atom lo us =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    apply List.all_eq_true.mpr
    intro u mem
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro yes
    have lt := Amount.le_sound yes root
    rw [Amount.eval_shift, Term.eval_amount, Nat.sub_zero] at lt
    exact Nat.not_succ_le_self _ (Nat.le_trans lt (Nat.le_trans ok.1 (ok.2 u mem)))
  | words _ _ ih =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    exact ih ok.1
  | inl _ ih | inr _ ih =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    exact ih ok
  | pair _ _ left right =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨left ok.1, right ok.2⟩

def compatible (out : Mark) (c : Clause) : Bool :=
  match c.bound with
  | .tag => !absent (inspect out c.path)
  | .exclude => !present (inspect out c.path)
  | _ => true

theorem compatible_sound {x y root : Tree} {out : Mark} {c : Clause}
    (ok : Holds root out y) (sat : c.Guarantee x y) : compatible out c = true := by
  simp only [compatible, Clause.Guarantee] at *
  cases hc : c.bound with
  | lower | upper | contents => rfl
  | tag =>
    rw [hc] at sat
    simp [not_absent ok sat]
  | exclude =>
    rw [hc] at sat
    cases yes : present (inspect out c.path)
    · rfl
    have := present_sound ok yes
    simp [sat] at this

end Post

def publish (k : Kind) (cs : List Clause) : Flow := fun input =>
  let cs := cs.filter (Post.active input)
  (Post.shapes (Post.leaf input cs) k []).filter fun out =>
    cs.all (Post.compatible out) && Post.possible out

theorem publish_sound {k : Kind} {cs : List Clause} (x : Tree) (y : k.denote)
    (ok : Satisfies cs x (k.measure.view y)) :
    Describes (publish k cs) x (k.measure.view y) := by
  intro root m known
  let facts := cs.filter (Post.active m)
  have sat : ∀ c ∈ facts, c.Guarantee x (k.measure.view y) := by
    intro c hc
    obtain ⟨member, yes⟩ := List.mem_filter.mp hc
    exact ok c member (Post.active_sound known yes)
  let leaf := Post.leaf m facts
  have good : leaf.Sound root (k.measure.view y) :=
    ⟨fun p v here => ⟨Post.amount_sound known sat p v here, Post.upperBounds_sound known sat p v here⟩,
     Post.rebase_sound known sat⟩
  obtain ⟨out,mem,holds⟩ :=
    Post.shapes_sound leaf root _ good k y [] (by simp [locate])
  have tags := List.all_eq_true.mpr (fun c hc => Post.compatible_sound holds (sat c hc))
  exact ⟨out, List.mem_filter.mpr ⟨mem, Bool.and_eq_true_iff.mpr
    ⟨tags, Post.possible_sound holds⟩⟩, holds⟩

end Lorenz.Fact
