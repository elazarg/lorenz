import Lorenz.Plugin.Prepare
import Lorenz.Plugin.Meter

/-!
# Bounded local storage during trace replay

Only the current binding of a written slot is needed. Reader lengths
and the four allowances never enter the local map. The bound counts
bindings and excludes the map's own overhead and all data buffers.
-/
namespace Lorenz.Plugin
open Wasm (Word)

def State.Scoped (s : State) (readers slots : Nat) : Prop :=
  ∀ i ∈ s.locals, 4 + readers ≤ i ∧ i < slots

namespace State.Scoped
variable {readers slots : Nat} {s : State}

theorem write (ok : s.Scoped readers slots) {i : Nat}
    (room : 4 + readers ≤ i ∧ i < slots) (v : Word) :
    (s.write i v).Scoped readers slots := by
  intro j mem
  rcases Std.HashMap.mem_insert.mp mem with eq | before
  · rwa [← beq_iff_eq.mp eq]
  exact ok j before

/-- A lookup outside the writable range still reads the original value. -/
theorem untouched (ok : s.Scoped readers slots) {i : Nat}
    (outside : i < 4 + readers ∨ slots ≤ i) : s.env i = s.params i := by
  have absent : i ∉ s.locals := by
    intro present
    have := ok i present
    omega
  simp [State.env, Std.HashMap.getElem?_eq_none absent]

theorem count (ok : s.Scoped readers slots) : s.locals.size ≤ slots - (4 + readers) := by
  have subset : s.locals.keys ⊆ List.range' (4 + readers) (slots - (4 + readers)) := by
    intro i mem
    have := ok i (Std.HashMap.mem_keys.mp mem)
    simp only [List.mem_range'_1]
    omega
  simpa using (Std.HashMap.nodup_keys.length_le_of_subset subset)

end State.Scoped

theorem Traversal.advance_scoped {readers slots : Nat} {s u : State} {t : Traversal}
    {rest next : Tails} {remaining : Nat}
    (safe : t.scoped readers slots = true) (before : s.Scoped readers slots)
    (run : t.advance rest s remaining = some (next,u)) : u.Scoped readers slots := by
  cases t <;> simp only [Traversal.scoped, Bool.and_eq_true, decide_eq_true_eq] at safe
  case each | down =>
    cases run
    exact before.write safe.2 _
  case zip =>
    cases run
    exact (before.write (by omega) _).write (by omega) _
  case merge =>
    simp only [Traversal.advance] at run
    split at run
    · cases run; exact before.write (by omega) _
    split at run
    · cases run; exact before.write (by omega) _
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp run
    split at step <;> cases step <;> exact before.write (by omega) _
  case times =>
    cases run
    exact before

theorem Code.eval_scoped {readers slots : Nat} {rs : Stream.Readers} {s t : State} {p : Code}
    (safe : p.scoped readers slots = true) (before : s.Scoped readers slots)
    (run : p.eval rs s = some t) : t.Scoped readers slots := by
  induction p generalizing s t with
  | skip | stop => cases run; exact before
  | set i e =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp run
    exact before.write safe.1 v
  | emit e | finish e =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp run
    exact before
  | update index old value hit =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    simp only [Code.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨k,_,arm⟩ := run
    split at arm
    · cases arm
      exact before.write safe.1.1.2 _
    · cases value with
      | none => cases arm; exact (before.write safe.1.1.1 _).write safe.1.1.2 _
      | some _ =>
        obtain ⟨v,_,done⟩ := Option.bind_eq_some_iff.mp arm
        cases done
        exact (before.write safe.1.1.1 _).write safe.1.1.2 _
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
  | probe r i e a b ha hb =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    simp only [Code.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨k,_,arm⟩ := run
    split at arm
    · exact ha safe.1.2 (before.write safe.1.1.1.2 _) arm
    exact hb safe.2 before arm
  | loop tr b body =>
    simp only [Code.scoped, Bool.and_eq_true] at safe
    have go (n : Nat) (rest : Tails) (a : State) (ok : a.Scoped readers slots)
        (exec : visits tr (b.eval rs) n rest a = some t) : t.Scoped readers slots := by
      induction n generalizing rest a with
      | zero => cases exec; exact ok
      | succ n ih =>
        obtain ⟨⟨next,s'⟩,step,more⟩ := Option.bind_eq_some_iff.mp exec
        obtain ⟨u,head,tail⟩ := Option.bind_eq_some_iff.mp more
        have middle := body safe.2 (Traversal.advance_scoped safe.1 ok step) head
        split at tail
        · cases tail; exact middle
        exact ih next u middle tail
    exact go (tr.fuel rs s) (tr.inputs rs) s before run

theorem Prepared.meter_scoped {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) {t : State}
    (ok : (c.plan.body.meter rs (initial rs args steps cells frames calls)).1 = some t) :
    t.Scoped c.plan.readers c.plan.slots := by
  rw [Code.meter_eval] at ok
  exact Code.eval_scoped c.safe (by simp [State.Scoped,initial]) ok

theorem Prepared.meter_slots {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) {t : State}
    (ok : (c.plan.body.meter rs (initial rs args steps cells frames calls)).1 = some t) :
    t.locals.size ≤ c.plan.slots - (4 + c.plan.readers) :=
  (c.meter_scoped rs args steps cells frames calls ok).count

end Lorenz.Plugin
