import Lorenz.Plugin.Saves
import Lorenz.Plugin.Price

/-!
# Fresh locals for reusable prices

A price may be used after subsequent stages have been priced.
`Stable` records exactly which prefix of locals suffices for a fact.
`Builds` discharges the extra assignments and gives the continuation
the same guarantee, with the new locals included in its prefix.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm

def Stable (w : Env) (slot : Nat) (P : Env → Prop) : Prop :=
  ∀ v, (∀ i < slot, v i = w i) → P v

def Builds (w : Env) (slot : Nat) (saves : List Expr) (P : Env → Prop) : Prop :=
  ∃ v, Saves.run w slot saves = some v ∧ Stable v (slot+saves.length) P

namespace Stable

variable {w : Env} {slot : Nat} {P Q : Env → Prop}

theorem now (h : Stable w slot P) : P w := h w (fun _ _ => rfl)

theorem map (h : Stable w slot P) (f : ∀ v, P v → Q v) : Stable w slot Q :=
  fun v ok => f v (h v ok)

theorem and (h : Stable w slot P) (q : Stable w slot Q) :
    Stable w slot (fun v => P v ∧ Q v) := fun v eq => ⟨h v eq,q v eq⟩

theorem later {v saves} (h : Stable w slot P) (ok : Saves.run w slot saves = some v) :
    Stable v (slot+saves.length) P := by
  intro u eq
  exact h u fun i hi => (eq i (by omega)).trans (Saves.earlier ok hi)

end Stable

namespace Builds

variable {w : Env} {slot : Nat} {xs ys : List Expr} {P Q : Env → Prop}

theorem nil (h : Stable w slot P) : Builds w slot [] P := ⟨w,rfl,h⟩

theorem map (h : Builds w slot xs P) (f : ∀ v, P v → Q v) : Builds w slot xs Q := by
  obtain ⟨v,run,hv⟩ := h
  exact ⟨v,run,hv.map f⟩

theorem thenDo (h : Builds w slot xs P)
    (f : ∀ v, Saves.run w slot xs = some v → Stable v (slot+xs.length) P →
      Builds v (slot+xs.length) ys Q) :
    Builds w slot (xs ++ ys) Q := by
  obtain ⟨v,run,hv⟩ := h
  obtain ⟨u,next,hu⟩ := f v run hv
  refine ⟨u,by rw [Saves.append,run]; exact next,?_⟩
  rwa [List.length_append,← Nat.add_assoc]

theorem extend (h : Builds w slot xs P) (q : Stable w slot Q) :
    Builds w slot xs (fun v => Q v ∧ P v) := by
  obtain ⟨v,run,hv⟩ := h
  exact ⟨v,run,fun u eq => ⟨q.later run u eq,hv u eq⟩⟩

theorem save {e n} (h : Price.Computes w e n) :
    Builds w slot [e] (fun v => Price.Computes v (.get slot) n) := by
  obtain ⟨x,hx,exactValue⟩ := h
  refine ⟨Wasm.store w slot x,by simp [Saves.run,hx],?_⟩
  intro v eq
  exact ⟨x,by simp [Expr.eval,eq slot (by simp),Wasm.store],exactValue⟩

end Builds

end Lorenz.Plugin.Pipeline
