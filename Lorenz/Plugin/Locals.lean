import Lorenz.Plugin.Prepare
import Lorenz.Plugin.Meter

/-!
# Bounded local storage during trace replay

Only the current binding of a written slot is needed. The five ABI
words never enter the local map. This counts bindings, excluding the
host data structure's own overhead and the input and output lists.
-/
namespace Lorenz.Plugin
open Wasm (Word)

def State.Scoped (s : State) (slots : Nat) : Prop :=
  ∀ i ∈ s.locals, 5 ≤ i ∧ i < slots

namespace State.Scoped
variable {slots : Nat} {s : State}

theorem write (ok : s.Scoped slots) {i : Nat} (room : 5 ≤ i ∧ i < slots) (v : Word) :
    (s.write i v).Scoped slots := by
  intro j mem
  rcases Std.HashMap.mem_insert.mp mem with eq | before
  · rwa [← beq_iff_eq.mp eq]
  exact ok j before

theorem count (ok : s.Scoped slots) : s.locals.size ≤ slots - 5 := by
  have subset : s.locals.keys ⊆ List.range' 5 (slots - 5) := by
    intro i mem
    have := ok i (Std.HashMap.mem_keys.mp mem)
    simp only [List.mem_range'_1]
    omega
  simpa using (Std.HashMap.nodup_keys.length_le_of_subset subset)

end State.Scoped

theorem Code.eval_scoped {slots : Nat} {xs : List Word} {s t : State} {p : Code}
    (safe : p.scoped slots = true) (before : s.Scoped slots) (run : p.eval xs s = some t) :
    t.Scoped slots := by
  induction p generalizing s t with
  | skip | stop => cases run; exact before
  | set i e =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp run
    exact before.write safe.1 v
  | emit e | finish e =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp run
    exact before
  | seq a b ha hb =>
    simp only [Code.scoped,Bool.and_eq_true] at safe
    obtain ⟨u,left,right⟩ := Option.bind_eq_some_iff.mp run
    have middle := ha safe.1 before left
    split at right
    · cases right; exact middle
    exact hb safe.2 middle right
  | branch e a b ha hb =>
    simp only [Code.scoped,Bool.and_eq_true] at safe
    simp only [Code.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨v,_,arm⟩ := run
    split at arm
    · exact hb safe.2 before arm
    exact ha safe.1.2 before arm
  | scan i b body =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    have loop (ys : List Word) (a : State) (ok : a.Scoped slots)
        (exec : visits i (b.eval xs) ys a = some t) : t.Scoped slots := by
      induction ys generalizing a with
      | nil => cases exec; exact ok
      | cons v vs ih =>
        obtain ⟨u,head,tail⟩ := Option.bind_eq_some_iff.mp exec
        have middle := body safe.2 (ok.write safe.1 v) head
        split at tail
        · cases tail; exact middle
        exact ih u middle tail
    exact loop xs s before run

theorem Prepared.meter_slots {e : Entry} (c : Prepared e) (xs args : List Word)
    (steps cells frames calls : Word) {t : State}
    (ok : (c.plan.body.meter xs (initial xs args steps cells frames calls)).1 = some t) :
    t.locals.size ≤ c.plan.slots - 5 := by
  rw [Code.meter_eval] at ok
  exact (Code.eval_scoped c.safe (by simp [State.Scoped,initial]) ok).count

end Lorenz.Plugin
