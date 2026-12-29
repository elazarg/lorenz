import Lorenz.Ledger
import Lorenz.Portable

/-!
# Spending from a public contract

Compute an interval on each possible exit using the same public transfer
as procedure postconditions. A lower bound on what comes back is an
upper bound on what can be spent. Unknown paths can always fall back to
the full grant. The proof covers all storage sizes and all bindings.
-/
namespace Lorenz.Store.SpendRange
open Named Static Ledger Fact Static.Transfer

/-- Subtract every returned owner of the requested type. Even if an
input list repeats a tag, funds of the same kind are aggregated. -/
private def debit (tag : String) (amount : Nat) : List Grant → Mark → SpendRange
  | [], _ => ⟨amount,amount⟩
  | g :: gs, out =>
    let r := debit tag amount gs out.snd
    if g.tag = tag then
      ⟨r.least - (ceiling out.fst).getD amount, r.most - (lower out.fst).eval (.atom 0)⟩
    else r

private theorem debit_ok (tag : String) (amount : Nat) (gs : List Grant)
    (y : Value (Grant.fields gs)) {out : Mark}
    (h : Holds (.atom 0) out ((layout (Grant.fields gs)).measure.view y)) :
    (debit tag amount gs out).Contains
      (amount - (layout (Grant.fields gs)).measure.units y tag) := by
  induction gs generalizing out with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons g gs ih =>
    obtain ⟨q,y⟩ := y
    change Holds _ _ (.pair (.atom q.balance) ((layout (Grant.fields gs)).measure.view y)) at h
    have rest := ih y h.snd
    have lo := lower_ok h.fst
    change (debit tag amount (g :: gs) out).Contains
      (amount - ((if g.tag = tag then q.balance else 0) +
        (layout (Grant.fields gs)).measure.units y tag))
    by_cases same : g.tag = tag
    · simp only [Contains,debit,same,ite_true] at rest ⊢
      cases hi : ceiling out.fst with
      | none =>
        have : (debit tag amount gs out.snd).least ≤ amount := by omega
        simp only [Option.getD_none]
        omega
      | some n =>
        have := ceiling_ok h.fst hi
        simp only [Option.getD_some]
        omega
    · simpa only [debit,same,ite_false,Nat.zero_add] using rest

def estimate (gs : List Grant) (exits : List Mark) (tag : String) : SpendRange :=
  let n := Grant.amountFor tag gs
  exits.foldr (fun out acc =>
    let r := debit tag n gs out
    ⟨min r.least acc.least, max r.most acc.most⟩) ⟨n,0⟩

private theorem estimate_ok (tag : String) (gs : List Grant) (exits : List Mark)
    (y : Value (Grant.fields gs))
    (h : ∃ out ∈ exits, Holds (.atom 0) out ((layout (Grant.fields gs)).measure.view y)) :
    (estimate gs exits tag).Contains
      (Grant.amountFor tag gs - (layout (Grant.fields gs)).measure.units y tag) := by
  obtain ⟨m,mem,h⟩ := h
  induction exits with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have ok := debit_ok tag (Grant.amountFor tag gs) gs y h
      exact ⟨Nat.le_trans (Nat.min_le_left ..) ok.1, Nat.le_trans ok.2 (Nat.le_max_left ..)⟩
    · have ok := ih later
      exact ⟨Nat.le_trans (Nat.min_le_right ..) ok.1, Nat.le_trans ok.2 (Nat.le_max_right ..)⟩

end Lorenz.Store.SpendRange

namespace Lorenz.Named
open Static Store Ledger Fact

/-- Share one symbolic traversal across all names. -/
def Enclosed.ranges (p : Enclosed) : SpendingGoals :=
  if p.grants.isEmpty then [] else
    let exits := p.work.flow (.known (.lit 0))
    let may := p.program.effects.maySpend
    p.grants.map fun g => (g.tag, if may g.tag = false then SpendRange.exact 0
      else SpendRange.estimate p.grants exits g.tag)

theorem Enclosed.range_sound (p : Enclosed) {tag : String} {r : SpendRange}
    (listed : (tag,r) ∈ p.ranges) (env : Providers) (s : Nat) :
    r.Contains (total spend tag ((p.program.link env).history sem observe () s)) := by
  unfold ranges at listed
  split at listed
  · contradiction
  obtain ⟨g,_,eq⟩ := List.mem_map.mp listed
  cases eq
  split
  · rename_i no
    exact (SpendRange.exact_iff _ _).mpr (p.program.effects.quiet g.tag no env () s)
  have facts := p.work.linked_describes env () s (.atom 0) (.known (.lit 0)) (known_ok rfl)
  have ok := SpendRange.estimate_ok g.tag p.grants _ _ facts
  have paid := (p.settles env s g.tag).2
  rw [(p.transfers env s g.tag).2] at paid
  rw [← Nat.eq_sub_of_add_eq paid] at ok
  exact ok

/-- A portable claim covers the *whole* inferred interval for a declared
name. Overlap with one feasible debit would be insufficient. -/
def coversSpending (rs costs : SpendingGoals) : Bool :=
  costs.all fun (tag,r) => rs.any fun (k,inner) => tag == k && r.covers inner

theorem coversSpending.entry {rs costs : SpendingGoals} (ok : coversSpending rs costs = true)
    {tag : String} {r : SpendRange} (asked : (tag,r) ∈ costs) :
    ∃ inner, (tag,inner) ∈ rs ∧ r.covers inner = true := by
  obtain ⟨⟨k,inner⟩,mem,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ asked)
  obtain ⟨same,yes⟩ := Bool.and_eq_true_iff.mp h
  have eq : tag = k := beq_iff_eq.mp same
  exact ⟨inner,eq ▸ mem,yes⟩

theorem Parsed.portable_range {root : Modules.Project} (p : Parsed root) {costs : SpendingGoals}
    (ok : coversSpending p.pool.ranges costs = true) (env : Providers) (s : Nat)
    {tag : String} {r : SpendRange} (asked : (tag,r) ∈ costs) :
    r.Contains (total spend tag ((p.block.link env).history sem observe () s)) := by
  obtain ⟨_,mem,covers⟩ := coversSpending.entry ok asked
  exact SpendRange.contains_of_covers covers (p.pool.range_sound mem env s)

theorem Parsed.portable_spends {root : Modules.Project} (p : Parsed root) {costs : SpendingGoals}
    (ok : coversSpending p.pool.ranges costs = true) (env : Providers) (s : Nat)
    {tag : String} {n : Nat} (asked : (tag,SpendRange.exact n) ∈ costs) :
    total spend tag ((p.block.link env).history sem observe () s) = n :=
  (SpendRange.exact_iff _ _).mp (p.portable_range ok env s asked)

end Lorenz.Named
