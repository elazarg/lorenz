import Lorenz.Balance

/-!
# An independent ceiling on the initial grants

A source author can choose the pool declaration. An embedding can supply
a closed list of permitted names and amounts. Check the total for each
name before running the program, including when no payment is expected.
-/
namespace Lorenz.Named
open Store Ledger Static

namespace Grant

/-- Even a zero grant must have an entry. Summing the declarations makes
the rule independent of the parser's duplicate-name rejection. -/
def exceeds (gs : List Grant) (limits : Spending) (g : Grant) : Bool :=
  match limits.lookup g.tag with
  | none => true
  | some cap => decide (cap < amountFor g.tag gs)

def checkLimits (gs : List Grant) (limits : Spending) : Except String Unit :=
  match gs.find? (exceeds gs limits) with
  | none => .ok ()
  | some g =>
    match limits.lookup g.tag with
    | none => .error s!"quota '{g.tag}' is absent from the caller's allowance"
    | some cap => .error s!"quota '{g.tag}' requests {amountFor g.tag gs}, caller allows {cap}"

theorem permitted {gs : List Grant} {limits : Spending} (ok : checkLimits gs limits = .ok ())
    {g : Grant} (mem : g ∈ gs) :
    ∃ cap, limits.lookup g.tag = some cap ∧ amountFor g.tag gs ≤ cap := by
  unfold checkLimits at ok
  cases eq : gs.find? (exceeds gs limits) with
  | some h =>
    simp only [eq] at ok
    split at ok <;> contradiction
  | none =>
    have yes := List.find?_eq_none.mp eq _ mem
    unfold exceeds at yes
    split at yes
    · contradiction
    · rename_i cap h
      exact ⟨cap,h,by simpa using yes⟩

theorem checkLimits_iff (gs : List Grant) (limits : Spending) :
    checkLimits gs limits = .ok () ↔
    ∀ g ∈ gs, ∃ cap, limits.lookup g.tag = some cap ∧ amountFor g.tag gs ≤ cap := by
  refine ⟨fun ok _ mem => permitted ok mem,?_⟩
  intro enough
  have clear : gs.find? (exceeds gs limits) = none := by
    apply List.find?_eq_none.mpr
    intro g mem
    obtain ⟨cap,h,le⟩ := enough g mem
    simp [exceeds,h,le]
  rw [checkLimits,clear]

/-- Compute the caller's demand in declaration order with a single
traversal of the events for the payment table. -/
def funding (gs : List Grant) (es : List Event) : List (String × Demand) :=
  if gs.isEmpty then [] else
    let paid := report es
    gs.map fun g => (g.tag,⟨amountFor g.tag gs,(paid.lookup g.tag).getD 0⟩)

theorem limited {gs : List Grant} {limits : Spending} (ok : checkLimits gs limits = .ok ())
    (tag : String) : amountFor tag gs ≤ (limits.lookup tag).getD 0 := by
  by_cases present : tag ∈ gs.map Grant.tag
  · obtain ⟨g,mem,rfl⟩ := List.mem_map.mp present
    obtain ⟨cap,h,le⟩ := permitted ok mem
    simpa only [h,Option.getD_some] using le
  · rw [absent present]
    exact Nat.zero_le _

end Grant

/-- The caller's allowance bounds every prefix under all substitutions.
A returned unit cannot also have been spent. -/
theorem Parsed.within_limits {root : Modules.Project} (p : Parsed root) {limits : Spending}
    (ok : Grant.checkLimits p.pool.grants limits = .ok ()) (env : Providers) (s : Nat)
    (tag : String) :
    let log := (p.block.link env).history sem observe () s
    let cap := (limits.lookup tag).getD 0
    total grant tag log ≤ cap ∧
      ∀ es, es <+: log → total spend tag es + total returned tag es ≤ cap := by
  have h := p.pool.settles env s tag
  have bound := Grant.limited ok tag
  refine ⟨Nat.le_trans (Nat.le_of_eq h.1) bound,?_⟩
  rintro es ⟨tail,eq⟩
  change es ++ tail = (p.pool.program.link env).history sem observe () s at eq
  have paid := h.2
  rw [← eq, Ledger.append, Ledger.append] at paid
  omega

/-- The policy check succeeds exactly when the caller authorizes all
declared names and can replay their gates. Every unused unit, including
the headroom above the requested grant, stays with the caller. -/
theorem Parsed.allowance_iff {root : Modules.Project} (p : Parsed root) (limits : Spending)
    (env : Providers) (s : Nat) :
    let log := (p.block.link env).history sem observe () s
    Grant.checkLimits p.pool.grants limits = .ok () ↔
    ∀ g ∈ p.pool.grants, ∃ cap, limits.lookup g.tag = some cap ∧
      Demand.replay (gates callerGate g.tag log) cap =
        some (cap - total spend g.tag log) := by
  intro log
  rw [Grant.checkLimits_iff]
  refine forall_congr' fun g => forall_congr' fun _ => exists_congr fun cap =>
    and_congr_right fun _ => ?_
  rw [Demand.replay_eq]
  have price : Demand.summarize (gates callerGate g.tag log) =
      ⟨Grant.amountFor g.tag p.pool.grants,total spend g.tag log⟩ :=
    p.pool.caller_demand env s _
  rw [price]
  simp only [Demand.remaining]
  split <;> simp_all <;> omega

/-- Every quota printed by funding is exactly the demand obtained by
replaying the receipt from the caller's side. -/
theorem Parsed.funding_quotas {root : Modules.Project} (p : Parsed root) {s : Nat}
    (r : Evaluate.Receipt p.block.code () s) (tag : String) (d : Demand) :
    (tag,d) ∈ Grant.funding p.pool.grants r.log ↔
      tag ∈ p.pool.grants.map Grant.tag ∧ d = Demand.summarize (gates callerGate tag r.log) := by
  have cost := p.pool.caller_demand .original s tag
  change Demand.summarize (gates callerGate tag ((p.block.link .original).history sem observe () s)) =
    ⟨Grant.amountFor tag p.pool.grants,
      total spend tag ((p.block.link .original).history sem observe () s)⟩ at cost
  rw [p.block.original,r.exactLog] at cost
  rw [cost]
  unfold Grant.funding
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · constructor
    · intro mem
      obtain ⟨g,listed,eq⟩ := List.mem_map.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨List.mem_map.mpr ⟨g,listed,rfl⟩,by rw [report_total]⟩
    · rintro ⟨listed,rfl⟩
      obtain ⟨g,mem,rfl⟩ := List.mem_map.mp listed
      exact List.mem_map.mpr ⟨g,mem,by simp only [report_total]⟩

/-- Running with exactly the reported peak leaves the caller the amount
returned by the program. A larger allowance adds its own unused headroom. -/
theorem Parsed.funding_return {root : Modules.Project} (p : Parsed root) {s : Nat}
    (r : Evaluate.Receipt p.block.code () s) {tag : String} {d : Demand}
    (listed : (tag,d) ∈ Grant.funding p.pool.grants r.log) :
    d.remaining d.peak = total returned tag r.log := by
  have cost := p.pool.caller_demand .original s tag
  have paid := (p.pool.settles .original s tag).2
  have log : (p.pool.program.link .original).history sem observe () s = r.log := by
    rw [p.pool.program.original]
    exact r.exactLog
  simp only [log] at cost paid
  rw [((p.funding_quotas r tag d).mp listed).2,cost]
  simp only [Demand.remaining]
  omega

end Lorenz.Named
