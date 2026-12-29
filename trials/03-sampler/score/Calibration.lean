import Lorenz.Proof.Client
import Lorenz.Portable

/-!
The same parsed client has two different complete release histories.
Its public result can still fix every word of the last array.
-/
namespace Sampler
open Lorenz Lorenz.Named Lorenz.Static Lorenz.Store

def first : String := include_str "../design/a.lorlib"
def second : String := include_str "../design/b.lorlib"

def client : Source :=
  ⟨"client.lor", [("provider.lorlib", first), ("client.lor", include_str "../reference/client.lor")]⟩

def allowed : Spending := [("Ticks",5), ("Energy",9)]

def answer : Claim :=
  ⟨⟨109,30,1⟩, .any, [("Ticks",.exact 2), ("Energy",.exact 4)]⟩

def receipt : List Word := [97,11,29,31,13,3,5]

def procedures (s : String) : List Procedure :=
  ((Source.single s).project.map (·.procs)).getD []

def replacement := Providers.select (procedures second)

/-- Each of the three procedure slots has a checked replacement. -/
theorem compatible : (procedures first).length = 3 ∧
    conforms (procedures second) (procedures first) = true := by
  decide +kernel

/-- The independent prediction covers every conforming implementation. -/
theorem certified :
    ∃ x : client.Client, Source.Guarantees x allowed answer (.suffix [receipt]) := by
  apply Source.checkPool_sound
  decide +kernel

def demand (ys : List (List Word)) : Verify.Goal :=
  { answer.goal with observation := .exact ys }

/-- Check a threshold for a specific environment, with no change to
the source, compiled client or public signature of its calls. -/
private def check (src : Source) (env : Providers) (ys : List (List Word)) : Bool :=
  match src.client? with
  | none => false
  | some x =>
    match Profile.table (x.parsed.block.link env) 0 Evaluate.changes with
    | none => false
    | some rows => decide (Profile.required (demand ys) rows = some 17)

private theorem minimum {src : Source} {x : src.Client} (loaded : src.client? = some x)
    {env : Providers} {ys : List (List Word)} (checked : check src env ys = true) (n : Nat) :
    17 ≤ n ↔ ∀ s ≥ n, Verify.Holds (x.parsed.block.link env) (demand ys) s := by
  simp only [check, loaded] at checked
  split at checked <;> try contradiction
  rename_i rows complete
  have price := of_decide_eq_true checked
  simpa [price] using (Profile.least_storage complete (demand ys) n)

def extras : List (List Word) := [[],[],[],receipt]

theorem both {x : client.Client} (loaded : client.client? = some x) (n : Nat) :
    (17 ≤ n ↔ ∀ s ≥ n, Verify.Holds (x.parsed.block.link .original) (demand [receipt]) s) ∧
    (17 ≤ n ↔ ∀ s ≥ n, Verify.Holds (x.parsed.block.link replacement) (demand extras) s) := by
  exact ⟨minimum loaded (by decide +kernel) n, minimum loaded (by decide +kernel) n⟩

private theorem exact_words {p : Verify.Program} {ys : List (List Word)} {s : Nat}
    (h : Verify.Holds p (demand ys) s) : (drops p s).map Buffer.data = ys :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h.2).2

/-- Even at a single sufficiently large size, no list is the complete
release history for all conforming providers. -/
theorem no_common_history {x : client.Client} (loaded : client.client? = some x)
    (s : Nat) (enough : 17 ≤ s) :
    ¬ ∃ ys, ∀ env : Providers, (drops (x.parsed.block.link env) s).map Buffer.data = ys := by
  rintro ⟨ys,h⟩
  obtain ⟨a,b⟩ := both loaded s
  have eq := (exact_words (a.mp enough s (Nat.le_refl _))).symm.trans
    ((h .original).trans ((h replacement).symm.trans (exact_words (b.mp enough s (Nat.le_refl _)))))
  have diff : [receipt] ≠ extras := by decide
  exact diff eq

/-- Both conclusions concern the same compiled pool. A complete
history is not determined even if a caller grants more storage. -/
theorem boundary :
    ∃ x : client.Client, Source.Guarantees x allowed answer (.suffix [receipt]) ∧
      ∀ s ≥ 30, ¬ ∃ ys, ∀ env : Providers,
        (drops (x.parsed.block.link env) s).map Buffer.data = ys := by
  obtain ⟨x,h⟩ := certified
  exact ⟨x,h,fun s hs => no_common_history h.loaded s (by omega)⟩

#print axioms compatible
#print axioms boundary

end Sampler
