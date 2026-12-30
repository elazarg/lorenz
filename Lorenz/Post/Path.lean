import Lorenz.Interval

/-!
# Reading observations through an exit

Missing and unknown paths have different meanings. Only a definitely missing
alternative discharges a conditional bound without checking its amount.
-/
namespace Lorenz.Fact

theorem locate_append (v : Tree) (p q : Path) :
    locate v (p ++ q) = (locate v p).bind (fun w => locate w q) := by
  induction p generalizing v with
  | nil => simp [locate]
  | cons d p ih => cases v <;> cases d <;> simp [locate, ih]

theorem locate_get {v w : Tree} {p : Path} (ok : locate v p = some w) :
    v.get p = w.get [] := by
  induction p generalizing v with
  | nil => simp [locate] at ok; rw [ok]
  | cons d p ih =>
    cases v <;> cases d <;> simp [locate, Tree.get] at * <;> exact ih ok

/-- A tag assertion requires the selected path to exist. Amount and sequence
assertions are conditional on their exit being present. -/
def Clause.Guarantee (c : Clause) (input output : Tree) : Prop :=
  match c.bound with
  | .tag => (locate output c.path).isSome = true
  | .exclude => locate output c.path = none
  | .contents p ts ps =>
    ∀ v, locate output c.path = some v → (Sequence.mk (.input p ps) ts).matchesAt input v
  | .lower t => (locate output c.path).isSome = true → t.eval input ≤ output.get c.path
  | .upper t => (locate output c.path).isSome = true → output.get c.path ≤ t.eval input

/-- Guarded progress is owed whenever the entry owner has enough room. -/
def Clause.Holds (c : Clause) (input output : Tree) : Prop :=
  Guard.Met c.guards input → c.Guarantee input output

def Satisfies (cs : List Clause) (input output : Tree) : Prop :=
  ∀ c ∈ cs, c.Holds input output

private theorem inputs_eq {root : Tree} {xs ys : List (BitVec 32)} {p : Path} {ps : List Path}
    (a : Sequence.inputs root xs p ps) (b : Sequence.inputs root ys p ps) : xs = ys := by
  induction ps generalizing p xs ys with
  | nil =>
    rw [Sequence.inputs] at a b
    exact Tree.words.inj (Option.some.inj (a.symm.trans b))
  | cons q qs ih =>
    obtain ⟨_,_,u,h,rfl⟩ := a
    obtain ⟨_,_,v,k,rfl⟩ := b
    rw [Tree.words.inj (Option.some.inj (u.symm.trans v)), ih h k]

/-- Read a public concatenation in the declared order, followed by
the suffix evaluated on the original arguments. -/
theorem Satisfies.concat_eq {cs : List Clause} {input output : Tree}
    {p q : Path} {qs : List Path} {ts : List Term} {result arg : String} {xs ys : List (BitVec 32)}
    (sat : Satisfies cs input output)
    (declared : ⟨p, .contents q ts qs, result, arg, []⟩ ∈ cs)
    (before : Sequence.inputs input xs q qs)
    (after : locate output p = some (.words ys)) : ys = xs ++ evalWords input ts := by
  obtain ⟨_,src,eq,_⟩ := sat _ declared (by simp [Guard.Met]) _ after
  exact (inputs_eq src before) ▸ Tree.words.inj eq

/-- Append a specific ordered suffix whenever the output path is reached. -/
theorem Satisfies.append_eq {cs : List Clause} {input output : Tree}
    {p q : Path} {ts : List Term} {result arg : String} {xs ys : List (BitVec 32)}
    (sat : Satisfies cs input output)
    (declared : ⟨p, .contents q ts, result, arg, []⟩ ∈ cs)
    (before : locate input q = some (.words xs))
    (after : locate output p = some (.words ys)) : ys = xs ++ evalWords input ts := by
  exact sat.concat_eq declared before after

/-- Eliminate a public sequence clause on a reached result path. The
conclusion is equality of lists, independent of the two capacities. -/
theorem Satisfies.contents_eq {cs : List Clause} {input output : Tree}
    {p q : Path} {result arg : String} {xs ys : List (BitVec 32)}
    (sat : Satisfies cs input output)
    (declared : ⟨p, .contents q, result, arg, []⟩ ∈ cs)
    (before : locate input q = some (.words xs))
    (after : locate output p = some (.words ys)) : ys = xs := by
  simpa [evalWords] using sat.append_eq declared before after

namespace Post

inductive Selection where
  | missing
  | opaquePath
  | here (m : Mark)

def inspect : Mark → Path → Selection
  | m, [] => .here m
  | .unknown, _ :: _ => .opaquePath
  | .pair a _, .fst :: p => inspect a p
  | .pair _ b, .snd :: p => inspect b p
  | .inl a, .inl :: p | .inr a, .inr :: p => inspect a p
  | _, _ => .missing

def Valid (root : Tree) (dest : Option Tree) : Selection → Prop
  | .missing => dest = none
  | .opaquePath => True
  | .here m => ∃ v, dest = some v ∧ Holds root m v

variable {root x : Tree} {m : Mark}

theorem inspect_sound (ok : Holds root m x) (p : Path) :
    Valid root (locate x p) (inspect m p) := by
  induction p generalizing m x with
  | nil => simp [inspect, locate, Valid, ok]
  | cons d p ih =>
    cases m with
    | unknown => trivial
    | atom | difference | words =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d <;> rfl
    | pair =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d with
      | fst => exact ih ok.1
      | snd => exact ih ok.2
      | _ => rfl
    | inl =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d with
      | inl => exact ih ok
      | _ => rfl
    | inr =>
      cases x <;> simp only [Holds] at ok <;> try contradiction
      cases d with
      | inr => exact ih ok
      | _ => rfl

/-- An array length and its sequence share the same address. Only the
numeric projection participates in arithmetic. -/
def numeric : Selection → Selection
  | .here (.words len _) => .here len
  | r => r

def origin : Selection → Option Sequence
  | .here m => m.origin
  | _ => none

theorem origin_sound (ok : Holds root m x) {p : Path} {q : Sequence}
    (yes : origin (inspect m p) = some q) :
    ∃ xs, locate x p = some (.words xs) ∧ q.matchesAt root (.words xs) := by
  have valid := inspect_sound ok p
  cases h : inspect m p <;> rw [h] at yes valid <;> try contradiction
  obtain ⟨v,hv,good⟩ := valid
  rename_i a
  change a.origin = some q at yes
  cases a <;> try contradiction
  cases v <;> try contradiction
  exact ⟨_, hv, good.origin q yes⟩

private def floorOf : Selection → Amount
  | .here m => Static.Transfer.lower m
  | _ => .lit 0

private def ceilingsOf : Selection → List Term
  | .here m => Static.Transfer.uppers m
  | _ => []

def lower (s : Selection) := floorOf (numeric s)
def uppers (s : Selection) := ceilingsOf (numeric s)

private theorem atom_bounds {n} (ok : Holds root m (.atom n)) :
    (floorOf (.here m)).eval root ≤ n ∧ ∀ t ∈ ceilingsOf (.here m), n ≤ t.eval root := by
  exact ⟨Static.Transfer.lower_ok ok, Static.Transfer.uppers_ok ok⟩

theorem bounds_sound (ok : Holds root m x) (p : Path) :
    (lower (inspect m p)).eval root ≤ x.get p ∧
      ∀ t ∈ uppers (inspect m p), x.get p ≤ t.eval root := by
  have valid := inspect_sound ok p
  cases h : inspect m p with
  | missing | opaquePath => exact ⟨Nat.zero_le _, by simp [uppers,numeric,ceilingsOf]⟩
  | here y =>
    rw [h, Valid] at valid
    obtain ⟨w,hw,good⟩ := valid
    rw [locate_get hw]
    cases y with
    | atom | difference =>
      cases w <;> simp only [Holds] at good <;> try contradiction
      exact atom_bounds good
    | words =>
      cases w <;> simp only [Holds] at good <;> try contradiction
      exact atom_bounds good.1
    | _ => exact ⟨Nat.zero_le _, by simp [uppers,numeric,ceilingsOf,Static.Transfer.uppers]⟩

theorem lower_sound (ok : Holds root m x) (p : Path) :
    (lower (inspect m p)).eval root ≤ x.get p :=
  (bounds_sound ok p).1

theorem upper_sound (ok : Holds root m x) (p : Path) {t : Term}
    (mem : t ∈ uppers (inspect m p)) : x.get p ≤ t.eval root :=
  (bounds_sound ok p).2 t mem

def absent : Selection → Bool
  | .missing => true
  | _ => false

def present : Selection → Bool
  | .here _ => true
  | _ => false

theorem not_absent (ok : Holds root m x) {p : Path} (has : (locate x p).isSome = true) :
    absent (inspect m p) = false := by
  have valid := inspect_sound ok p
  cases h : inspect m p with
  | missing => rw [h, Valid] at valid; simp [valid] at has
  | _ => rfl

theorem present_sound (ok : Holds root m x) {p : Path} (yes : present (inspect m p) = true) :
    (locate x p).isSome = true := by
  have valid := inspect_sound ok p
  cases lookup : inspect m p <;> simp [lookup, present] at yes
  rw [lookup, Valid] at valid
  obtain ⟨_, hw, _⟩ := valid
  simp [hw]

theorem absent_sound (ok : Holds root m x) {p : Path} (yes : absent (inspect m p) = true) :
    locate x p = none := by
  have valid := inspect_sound ok p
  cases lookup : inspect m p <;> simp [lookup, absent] at yes
  rw [lookup, Valid] at valid
  exact valid

def proves (m : Mark) (c : Clause) : Bool :=
  let r := inspect m c.path
  match c.bound with
  | .tag => present r
  | .exclude => absent r
  | .contents p ts ps => absent r || decide (origin r = some ⟨.input p ps,ts⟩)
  | .lower t => absent r || t.amount.le (lower r)
  | .upper t => absent r || (uppers r).any (·.le t)

theorem proves_sound {c : Clause} (ok : Holds root m x) (yes : proves m c = true) :
    c.Guarantee root x := by
  simp only [proves, Clause.Guarantee] at *
  cases h : c.bound with
  | tag => rw [h] at yes; exact present_sound ok yes
  | exclude => rw [h] at yes; exact absent_sound ok yes
  | contents p ts ps =>
    intro v here
    have has : (locate x c.path).isSome = true := by simp [here]
    simp only [h, not_absent ok has, Bool.false_or, decide_eq_true_eq] at yes
    obtain ⟨xs, out, orig⟩ := origin_sound ok yes
    exact Option.some.inj (out.symm.trans here) ▸ orig
  | lower t =>
    intro has
    simp only [h, not_absent ok has, Bool.false_or] at yes
    rw [← Term.eval_amount]
    exact Nat.le_trans (Amount.le_sound yes root) (lower_sound ok _)
  | upper t =>
    intro has
    simp only [h, not_absent ok has, Bool.false_or] at yes
    obtain ⟨s, mem, le⟩ := List.any_eq_true.mp yes
    exact Nat.le_trans (upper_sound ok _ mem) (Term.le_sound le root)

end Post
end Lorenz.Fact
