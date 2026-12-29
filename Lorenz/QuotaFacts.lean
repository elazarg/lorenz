import Lorenz.Accounts
import Lorenz.Post

/-!
# Quota bounds at procedure calls

Each returned balance is at most the sum of the amounts received under
that name. This follows from the account of every implementation, even
when the provider promises nothing about its return values.
-/
namespace Lorenz.Static.Kind
open Fact

private def under (d : Dir) (q : String × Path) : String × Path := (q.1,d :: q.2)

/-- All balance observations in a type. An absent branch contributes zero. -/
def quotas : Kind → List (String × Path)
  | .quota t => [(t,[])]
  | .pair a b => a.quotas.map (under .fst) ++ b.quotas.map (under .snd)
  | .sum a b => a.quotas.map (under .inl) ++ b.quotas.map (under .inr)
  | .sealed _ k => k.quotas
  | _ => []

def balances (k : Kind) (tag : String) : List Path :=
  (k.quotas.filter (·.1 == tag)).map Prod.snd

/-- Reading every balance of a name recovers its aggregate account. -/
theorem units_eq (k : Kind) (x : k.denote) (tag : String) :
    k.measure.units x tag = ((k.balances tag).map (k.measure.view x).get).sum := by
  induction k with
  | quota t => by_cases same : t = tag <;>
      simp [measure, quotaSize, balances, quotas, same, Tree.get]
  | pair a b l r =>
    simp [measure, Static.pair, l, r, balances, quotas, List.filter_map,
      List.map_map, Function.comp_def, under, Tree.get]
  | sum a b l r =>
    cases x <;> simp [measure, Static.sum, l, r, balances, quotas, List.filter_map,
      List.map_map, Function.comp_def, under, Tree.get, List.map_const', List.sum_replicate_nat]
  | sealed _ _ ih => exact ih x
  | _ => rfl

theorem balance_le (k : Kind) (x : k.denote) {t : String} {p : Path}
    (mem : (t,p) ∈ k.quotas) : (k.measure.view x).get p ≤ k.measure.units x t := by
  have h : p ∈ k.balances t := List.mem_map.mpr ⟨(t,p), List.mem_filter.mpr ⟨mem,by simp⟩, rfl⟩
  rw [units_eq]
  generalize k.balances t = ps at h ⊢
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

end Lorenz.Static.Kind

namespace Lorenz.Named.Signature
open Static Store Fact

private def total (m : Mark) : List Path → Mark
  | [] => .known (.lit 0)
  | p :: ps => Transfer.add (.atom (.lit 0) (Post.uppers (Post.inspect m p))) (total m ps)

private theorem total_ok {root x : Tree} {m : Mark} (known : Holds root m x) (ps : List Path) :
    Holds root (total m ps) (.atom (ps.map x.get).sum) := by
  induction ps with
  | nil => exact known_ok (t := .lit 0) rfl
  | cons p ps ih =>
    exact Transfer.add_ok ⟨Nat.zero_le _, fun _ hu => Post.upper_sound known p hu⟩ ih

/-- Keep the input reference when there is a single source. Several
inputs of the same tag may be merged, so only their sum caps the result.
Use a constant ceiling for the sum if the caller knows one. -/
private def ceiling (m : Mark) : List Path → Option Term
  | [p] => some (.ref p)
  | ps => (Transfer.ceiling (total m ps)).map Term.lit

private theorem ceiling_ok {root x : Tree} {m : Mark} (known : Holds root m x)
    {ps : List Path} {t : Term} (yes : ceiling m ps = some t) :
    (ps.map x.get).sum ≤ t.eval x := by
  unfold ceiling at yes
  split at yes
  · cases yes
    simp [Term.eval]
  · obtain ⟨n,h,rfl⟩ := Option.map_eq_some_iff.mp yes
    exact Transfer.ceiling_ok (total_ok known _) h

private def consequence (src : Kind) (m : Mark) (q : String × Path) : Option Clause :=
  (ceiling m (src.balances q.1)).map fun t => ⟨q.2, .upper t, q.1, q.1, []⟩

/-- Derive extra bounds internally from the types. Keep the public
clauses and the compatibility test independent of these consequences. -/
def publish (b : Signature) : Flow := fun m =>
  let dst := layout b.results
  let extra := dst.quotas.filterMap (consequence (layout b.params) m)
  Fact.publish dst (b.clauses ++ extra) m

theorem Implementation.publish_sound {b : Signature} (f : b.Implementation) (x : b.Input) (s : Nat) :
    Describes b.publish ((layout b.params).measure.view x)
      ((layout b.results).measure.view (f.code.run sem x s).1) := by
  intro root m known
  refine Fact.publish_sound _ _ ?_ root m known
  intro c mem
  rcases List.mem_append.mp mem with decl | extra
  · exact f.facts x s c decl
  obtain ⟨⟨tag,p⟩,slot,eq⟩ := List.mem_filterMap.mp extra
  obtain ⟨t,yes,rfl⟩ := Option.map_eq_some_iff.mp eq
  have h := (layout b.results).balance_le (f.code.run sem x s).1 slot
  have paid := f.conserves x s tag
  have cap := Nat.le_trans h (Nat.le.intro paid)
  rw [Kind.units_eq] at cap
  intro _ _
  exact Nat.le_trans cap (ceiling_ok known yes)

end Lorenz.Named.Signature
