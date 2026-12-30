import Lorenz.Plugin.Entry

/-!
# What a plugin replacement must preserve at the call boundary

For the same inputs and arguments, one accepting call with one credit
distinguishes all three possibilities before settlement. A client may
also observe scratch writes, execution cost and the target bill. Those
require separate comparisons.
-/
namespace Lorenz.Plugin
open Scalar

/-- A proposed payload is observable even when the host will refuse it.
Invalid input differs from a valid empty payload and from budget denial. -/
inductive Publication where
  | denied
  | invalid
  | offer (words : List Word)
  deriving DecidableEq, Repr

namespace Publication

def finish (calls : Nat) (host : List Word → Bool) : Publication → Outcome
  | .denied => ⟨0,none⟩
  | .invalid => ⟨1,none⟩
  | .offer xs =>
      if 0 < calls then ⟨if host xs then 4 else 3,some xs⟩ else ⟨2,none⟩

theorem probe {x y : Publication} :
    x.finish 1 (fun _ => true) = y.finish 1 (fun _ => true) ↔ x = y := by
  cases x <;> cases y <;> simp [finish]

end Publication

namespace Entry

variable (e f : Entry) (rs : Stream.Readers) (args : List Word) (b : Budget)

def offer : Option (List Word) :=
  let r := e.provider.run rs args
  if r.2 != 0 then some r.1 else none

def publication : Publication :=
  if e.admitted (sizes rs) b then
    ((e.offer rs args).map Publication.offer).getD .invalid
  else .denied

theorem run_publication (calls : Nat) (host : List Word → Bool) :
    e.run rs args b calls host = (e.publication rs args b).finish calls host := by
  by_cases h : (e.provider.run rs args).2 = 0#32 <;>
    cases ha : e.admitted (sizes rs) b <;>
    simp [run, publication, offer, ha, h, settle_eq, Publication.finish]

/-- The probe is a complete test of *settlement* at this input and budget.
It does not quantify over input values or budget boundaries for us. -/
theorem probe_iff :
    e.run rs args b 1 (fun _ => true) = f.run rs args b 1 (fun _ => true) ↔
      ∀ calls host, e.run rs args b calls host = f.run rs args b calls host := by
  refine ⟨fun h calls host => ?_,fun h => h 1 _⟩
  rw [run_publication, run_publication, Publication.probe] at h
  rw [run_publication, run_publication, h]

theorem agree_iff :
    (∀ calls host, e.run rs args b calls host = f.run rs args b calls host) ↔
      e.admitted (sizes rs) b = f.admitted (sizes rs) b ∧
      (e.admitted (sizes rs) b = true → e.offer rs args = f.offer rs args) := by
  rw [← probe_iff, run_publication, run_publication, Publication.probe]
  unfold publication
  cases e.admitted (sizes rs) b <;> cases f.admitted (sizes rs) b <;>
    cases e.offer rs args <;> cases f.offer rs args <;> simp

private theorem transfer_quote (same :
    e.run rs args (e.quote (sizes rs)) 1 (fun _ => true) =
    f.run rs args (e.quote (sizes rs)) 1 (fun _ => true))
    (gate : e.admitted (sizes rs) b = true) :
    f.admitted (sizes rs) b = true ∧ e.offer rs args = f.offer rs args := by
  have ⟨length,steps,cells,frames⟩ := (e.admitted_iff _ _).mp gate
  have own : e.admitted (sizes rs) (e.quote (sizes rs)) = true :=
    (e.admitted_iff _ _).mpr ⟨length,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  rw [probe_iff, agree_iff] at same
  obtain ⟨ok,work,room,_⟩ := (f.admitted_iff _ _).mp (same.1 ▸ own)
  exact ⟨(f.admitted_iff _ _).mpr ⟨ok,Nat.le_trans work steps,Nat.le_trans room cells,frames⟩,same.2 own⟩

/-- Two source-level probes suffice for *all* budgets on these inputs.
Check each provider at its own quote. If one lowers its quote, a test
at the larger quote alone can miss a changed denial. Source budgets here
range over naturals, so an oversized quote may exceed the guest ABI. -/
theorem quotes_iff :
    (∀ b calls host, e.run rs args b calls host = f.run rs args b calls host) ↔
      (e.run rs args (e.quote (sizes rs)) 1 (fun _ => true) =
        f.run rs args (e.quote (sizes rs)) 1 (fun _ => true)) ∧
      (e.run rs args (f.quote (sizes rs)) 1 (fun _ => true) =
        f.run rs args (f.quote (sizes rs)) 1 (fun _ => true)) := by
  refine ⟨fun h => ⟨h _ _ _,h _ _ _⟩,fun ⟨he,hf⟩ b => ?_⟩
  rw [agree_iff]
  have ef := e.transfer_quote f rs args b he
  have fe := f.transfer_quote e rs args b hf.symm
  exact ⟨Bool.eq_iff_iff.mpr ⟨fun ok => (ef ok).1,fun ok => (fe ok).1⟩,fun ok => (ef ok).2⟩

end Entry
end Lorenz.Plugin
