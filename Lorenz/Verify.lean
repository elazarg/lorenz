import Lorenz.Stable
import Lorenz.Source

/-!
# Checking a budget and a data promise for every larger pool

Changing free storage can change the branch and the price. Check each
possible allocation change, skipping the intervals between them. The stability
lemma covers the entire remaining tail. Exhausting the search allowance
is inconclusive. No such allowance appears in the theorem's conclusion.
-/
namespace Lorenz.Verify

open Store

abbrev Program := Prog Op Unit Unit

inductive Observation where
  | any
  | first (words : List Word)
  | exact (words : List (List Word))
  | suffix (words : List (List Word))
  | published (words : List (List Word))
  deriving DecidableEq

def Observation.channel : Observation → Channel
  | .published _ => .published
  | _ => .audit

structure Goal where
  steps : Nat
  frames : Nat
  observation : Observation := .any
  spends : SpendingGoals := []

def Goal.budget (g : Goal) (cells : Nat) : Budget := ⟨g.steps, cells, g.frames⟩

def Observation.accepts (o : Observation) (bs : List Buffer) : Bool :=
  match o, bs with
  | .any, _ => true
  | .first _, [] => false
  | .first words, b :: _ => words.isPrefixOf b.data
  | .exact words, drops | .published words, drops => decide (drops.map Buffer.data = words)
  | .suffix words, drops => words.isSuffixOf (drops.map Buffer.data)

def Goal.accepts (g : Goal) (bs : List Buffer) (actual : Spending) : Bool :=
  (g.spends.all fun (tag,r) => r.accepts (actual.lookup tag)) && g.observation.accepts bs

/-- A public result observes only publications. Every other array goal
observes all releases. Either way, admission covers the entire cleanup. -/
def Holds (p : Program) (g : Goal) (s : Nat) : Prop :=
  p.admit sem () (g.budget s) = some (p.run sem () s) ∧
    g.accepts (observations g.observation.channel p s) (spending p s) = true

inductive Failure where
  | denied (cells : Nat) (reason : Prog.Denied)
  | mismatch (cells : Nat) (observed : List Buffer) (spent : Spending)
  | unknown (last : Nat)

def probe (p : Program) (g : Goal) (s : Nat) : Except Failure (Option Nat) :=
  match p.attempt sem () (g.budget s) with
  | .error why => .error (.denied s why)
  | .ok _ =>
    let es := events p s
    let bs := es.filterMap g.observation.channel.buffer?
    let spent := Ledger.report es
    if g.accepts bs spent then .ok (jump es)
    else .error (.mismatch s bs spent)

def sweep (p : Program) (g : Goal) (s : Nat) (fuel : Nat) : Except Failure Nat :=
  match probe p g s with
  | .error e => .error e
  | .ok none => .ok s
  | .ok (some gap) =>
    match fuel with
    | 0 => .error (.unknown s)
    | n+1 => sweep p g (s+gap) n

variable {p : Program} {g : Goal} {s t last : Nat}

theorem probe_sound {next : Option Nat} (h : probe p g s = .ok next) :
    Holds p g s ∧ jump (events p s) = next := by
  unfold probe at h
  cases admit : p.attempt sem () (g.budget s) with
  | error why => simp [admit] at h
  | ok out =>
    have eq : p.admit sem () (g.budget s) = some out := by simp [Prog.admit, admit, Except.toOption]
    have run := ((Prog.admit_iff Store.valid _ _ _ _).mp eq).1
    change p.run sem () s = out at run
    rw [← run] at eq
    simp only [admit] at h
    split at h
    · rename_i words
      cases h
      exact ⟨⟨eq, words⟩, rfl⟩
    · contradiction

def FirstBad (p : Program) (g : Goal) (s bad : Nat) : Prop :=
  s ≤ bad ∧ ¬ Holds p g bad ∧ ∀ t ≥ s, t < bad → Holds p g t

/-- A failure identifies the smallest counterexample in the requested range.
An inconclusive result certifies only the initial finite interval. -/
def Correct (p : Program) (g : Goal) (s : Nat) : Except Failure Nat → Prop
  | .ok last => (∀ t ≥ s, Holds p g t) ∧ s ≤ last ∧ Clear (events p last)
  | .error (.denied bad _) | .error (.mismatch bad _ _) => FirstBad p g s bad
  | .error (.unknown last) => ∀ t ≥ s, t ≤ last → Holds p g t

theorem probe_error {e : Failure} (h : probe p g s = .error e) :
    Correct p g s (.error e) := by
  unfold probe at h
  cases admit : p.attempt sem () (g.budget s) with
  | error why =>
    simp only [admit, Except.error.injEq] at h
    subst e
    exact ⟨Nat.le_refl _, fun ok => by simpa [Prog.admit, admit, Except.toOption] using ok.1,
      fun _ lo hi => by omega⟩
  | ok out =>
    simp only [admit] at h
    split at h
    · contradiction
    · rename_i wrong
      cases h
      exact ⟨Nat.le_refl _, fun ok => wrong ok.2, fun _ lo hi => by omega⟩

private theorem extend {r : Except Failure Nat}
    (before : ∀ n ≥ s, n < t → Holds p g n) (le : s ≤ t)
    (after : Correct p g t r) : Correct p g s r := by
  cases r with
  | ok last =>
    refine ⟨fun n lo => ?_, Nat.le_trans le after.2.1, after.2.2⟩
    by_cases lt : n < t
    · exact before n lo lt
    · exact after.1 n (by omega)
  | error e =>
    cases e with
    | unknown last =>
      intro n lo hi
      by_cases lt : n < t
      · exact before n lo lt
      · exact after n (by omega) hi
    | denied bad _ | mismatch bad _ _ =>
      refine ⟨Nat.le_trans le after.1, after.2.1, fun n lo hi => ?_⟩
      by_cases lt : n < t
      · exact before n lo lt
      · exact after.2.2 n (by omega) hi

private theorem unchanged (h : Holds p g s) (le : s ≤ t)
    (same : p.run sem () t = p.run sem () s)
    (words : observations g.observation.channel p t = observations g.observation.channel p s)
    (paid : spending p t = spending p s) :
    Holds p g t := by
  obtain ⟨_, steps, cells, frames⟩ := (Prog.admit_iff Store.valid _ _ _ _).mp h.1
  constructor
  · refine (Prog.admit_iff Store.valid _ _ _ _).mpr ⟨rfl, ?_⟩
    rw [same]
    exact ⟨steps, Nat.le_trans cells le, frames⟩
  · rw [words, paid]
    exact h.2

private theorem tail (h : probe p g s = .ok none) : Correct p g s (.ok s) := by
  obtain ⟨holds, jumpEq⟩ := probe_sound h
  have clear := jump_none jumpEq
  refine ⟨fun t le => ?_, Nat.le_refl _, clear⟩
  rw [events_eq] at clear
  obtain ⟨same, history⟩ := stable p () le clear
  exact unchanged holds le same (by rw [observations_eq, history, ← observations_eq])
    (by simp only [spending, events_eq, history])

theorem sweep_correct (p : Program) (g : Goal) (s fuel : Nat) :
    Correct p g s (sweep p g s fuel) := by
  induction fuel generalizing s with
  | zero =>
    rw [sweep]
    cases h : probe p g s with
    | error => exact probe_error h
    | ok next =>
      cases next with
      | none => exact tail h
      | some gap =>
        intro t lo hi
        obtain rfl : t = s := by omega
        exact (probe_sound h).1
  | succ n ih =>
    rw [sweep]
    cases h : probe p g s with
    | error => exact probe_error h
    | ok next =>
      cases next with
      | none => exact tail h
      | some gap =>
        refine extend ?_ (Nat.le_add_right _ _) (ih (s+gap))
        intro t lo hi
        obtain ⟨holds, eq⟩ := probe_sound h
        have safe := jump_some eq (show t-s < gap by omega)
        rw [events_eq] at safe
        obtain ⟨same, words, spent⟩ := interval_in g.observation.channel p () lo safe
        exact unchanged holds lo same (by rw [observations_eq, words, ← observations_eq])
          (by simp only [spending, events_eq, spent])

theorem sweep_sound {fuel : Nat} (ok : sweep p g s fuel = .ok last) :
    ∀ t ≥ s, Holds p g t := by
  have correct := sweep_correct p g s fuel
  rw [ok] at correct
  exact correct.1

theorem source_sound {src : String} {block : Static.Block Static.unitSize Static.unitSize}
    {fuel : Nat} (checked : Source.check src = .ok block)
    (ok : sweep block.code g s fuel = .ok last) (le : s ≤ t) :
    Source.compile src = .ok block.code ∧ Holds block.code g t ∧
    let final := (block.code.run sem () t).2.remaining (g.budget t)
    final.cells = t ∧ final.frames = g.frames ∧ final.steps ≤ g.steps ∧
    (final.steps : Int) + (block.code.run sem () t).2.steps.net = g.steps := by
  have holds := sweep_sound ok t le
  exact ⟨by rw [Source.compile, checked]; rfl, holds, block.settled _ _ holds.1⟩

theorem all_drops {fuel steps frames : Nat} {expected : List (List Word)}
    (ok : sweep p ⟨steps,frames,.exact expected,[]⟩ s fuel = .ok last) (le : s ≤ t) :
    p.admit sem () ⟨steps,t,frames⟩ = some (p.run sem () t) ∧
      (drops p t).map Buffer.data = expected := by
  have h := sweep_sound ok t le
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem Holds.published {steps frames : Nat} {expected : List (List Word)} {costs : SpendingGoals}
    (h : Holds p ⟨steps,frames,.published expected,costs⟩ s) :
    (publications p s).map Buffer.data = expected :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h.2).2

theorem Holds.suffix {steps frames : Nat} {expected : List (List Word)} {costs : SpendingGoals}
    (h : Holds p ⟨steps,frames,.suffix expected,costs⟩ s) :
    ∃ earlier, earlier ++ expected = (drops p s).map Buffer.data :=
  List.isSuffixOf_iff_suffix.mp (Bool.and_eq_true_iff.mp h.2).2

theorem Holds.spending_range {tag : String} {r : SpendRange} (h : Holds p g s)
    (asked : (tag,r) ∈ g.spends) :
    r.Contains (Ledger.total Ledger.spend tag (events p s)) := by
  have all := (Bool.and_eq_true_iff.mp h.2).1
  obtain ⟨n,cost,inside⟩ := SpendRange.accepts_iff.mp (List.all_eq_true.mp all _ asked)
  change (spending p s).lookup tag = some n at cost
  rw [← Ledger.report_total, ← spending, cost]
  exact inside

theorem Holds.spends {tag : String} {n : Nat} (h : Holds p g s)
    (asked : (tag,SpendRange.exact n) ∈ g.spends) :
    Ledger.total Ledger.spend tag (events p s) = n :=
  (SpendRange.exact_iff _ _).mp (h.spending_range asked)

end Lorenz.Verify
