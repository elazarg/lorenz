import Lorenz.Post.Path

/-!
# Preservation of procedure postconditions

Match both the public name and its resolved position. A stronger bound
suffices. A symbolic promise retains the same input observation. The
order of clauses is irrelevant.
-/
namespace Lorenz.Fact

/-- Order terms by their values. When both refer to an input, its
public name must agree as well as its resolved position. -/
private def namedLe (a b : Term) (ia ib : String) : Bool :=
  a.le b && match a, b with
    | .ref .., .ref .. => decide (ia = ib)
    | _, _ => true

/-- A provider may need fewer resources. Each of its requirements
must follow from a requirement in the original conjunction. -/
private def Guard.weaker (a b : Guard) : Bool :=
  decide (a.label = b.label ∧ a.path = b.path ∧ a.direction = b.direction) &&
    match a.direction with
    | .lower => namedLe a.threshold b.threshold a.input b.input
    | .upper => namedLe b.threshold a.threshold b.input a.input

def Guard.covers (actual required : List Guard) : Bool :=
  actual.all fun a => required.any fun b => a.weaker b

theorem Guard.covers_refl (gs : List Guard) : Guard.covers gs gs = true := by
  apply List.all_eq_true.mpr
  intro g member
  apply List.any_eq_true.mpr
  exact ⟨g,member,by cases e : g.direction <;> cases t : g.threshold <;> simp [weaker,e,t,namedLe]⟩

theorem Guard.covers_sound {actual required : List Guard} {x : Tree}
    (ok : Guard.covers actual required = true) (h : Met required x) : Met actual x := by
  intro a ha
  obtain ⟨b,hb,weaker⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok a ha)
  simp only [Guard.weaker, Bool.and_eq_true, decide_eq_true_eq] at weaker
  obtain ⟨⟨_,path,dir⟩,le⟩ := weaker
  specialize h b hb
  cases e : a.direction <;> simp only [path, ← dir, e, Direction.holds, namedLe, Bool.and_eq_true] at le h ⊢
  · exact Nat.le_trans (Term.le_sound le.1 x) h
  · exact Nat.le_trans h (Term.le_sound le.1 x)

def Clause.covers (actual required : Clause) : Bool :=
  Guard.covers actual.guards required.guards &&
    decide (actual.path = required.path ∧ actual.result = required.result) &&
    match actual.bound, required.bound with
    | .tag, .tag | .exclude, .exclude => true
    | .contents a xs ps, .contents b ys qs =>
      decide (a = b ∧ ps = qs ∧ xs = ys ∧ actual.input = required.input)
    | .lower a, .lower b => namedLe b a required.input actual.input
    | .upper a, .upper b => namedLe a b actual.input required.input
    | _, _ => false

theorem Clause.covers_refl (c : Clause) : c.covers c = true := by
  unfold covers
  rw [Guard.covers_refl]
  cases c.bound with
  | tag | exclude | contents => simp
  | lower t | upper t => cases t <;> simp [namedLe]

theorem Clause.covers_sound {a b : Clause} {x y : Tree}
    (ok : a.covers b = true) (h : a.Holds x y) : b.Holds x y := by
  obtain ⟨p, aa, ta, ia, ga⟩ := a
  obtain ⟨q, bb, tb, ib, gb⟩ := b
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨guardOk, rfl, _⟩, valid⟩ := ok
  intro met
  specialize h (Guard.covers_sound guardOk met)
  cases aa <;> cases bb <;> simp only [namedLe, Bool.and_eq_true] at valid <;> try contradiction
  · exact h
  · exact h
  · simp only [decide_eq_true_eq] at valid
    rw [← valid.1, ← valid.2.1, ← valid.2.2.1]
    exact h
  · exact fun present => Nat.le_trans (Term.le_sound valid.1 x) (h present)
  · exact fun present => Nat.le_trans (h present) (Term.le_sound valid.1 x)

def covers (actual required : List Clause) : Bool :=
  required.all fun b => actual.any fun a => a.covers b

theorem covers_refl (cs : List Clause) : covers cs cs = true :=
  List.all_eq_true.mpr fun c hc => List.any_eq_true.mpr ⟨c, hc, c.covers_refl⟩

theorem covers_sound {actual required : List Clause} {x y : Tree}
    (ok : covers actual required = true) (h : Satisfies actual x y) : Satisfies required x y := by
  intro b hb
  obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok b hb)
  exact Clause.covers_sound yes (h a ha)

end Lorenz.Fact
