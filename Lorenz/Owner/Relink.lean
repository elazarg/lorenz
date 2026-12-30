import Lorenz.Owner.Call
import Lorenz.Plugin.Compare

/-!
# Replace an import of an owning procedure

Recheck the export as well as the provider. An implementation with a
cheaper public contract may still require a larger generated transport.
Strict replacement additionally checks equality of offers and gates.
-/
namespace Lorenz.Owner
open Scalar Named

structure Relink {files provider key} (s : Rebuilt files provider key)
    (name : String) (limit : Nat) (o : Origin) (strict : Bool) where
  before : Selected s.client name limit o
  after : Selected s.candidate name limit o
  contract : after.proc.replaces before.proc
  format : before.build.format = after.build.format
  paid : after.build.entry.covers before.build.entry
  same : strict → before.build.entry.Agrees after.build.entry

variable {files provider key} {s : Rebuilt files provider key} {name : String} {limit : Nat} {o : Origin}

def relink (s : Rebuilt files provider key) (name : String) (limit : Nat) (o : Origin) (strict : Bool) :
    Except String (Relink s name limit o strict) := do
  let a ← target s.client name limit o
  let b ← (target s.candidate name limit o).mapError (s!"relinked client: {·}")
  if contract : b.proc.replaces a.proc then
    if format : a.build.format = b.build.format then
      if paid : b.build.entry.covers a.build.entry then
        if exact : strict then
          match Plugin.Entry.compareGates paid "cannot prove identical admission gates for the owner transport" with
          | .ok law => return ⟨a,b,contract,format,paid,fun _ => law.down⟩
          | .error msg => throw msg
        else return ⟨a,b,contract,format,paid,fun h => (exact h).elim⟩
      throw s!"cannot preserve transport grants for owning procedure '{name}'"
    throw s!"owner return format changed from {a.build.format.name} to {b.build.format.name}"
  throw s!"cannot preserve signature, budget or postconditions of owning procedure '{name}'"

private theorem Artifact.shape {p : Procedure} (a : Artifact p limit o) :
    a.entry.provider.readers.length = 1 ∧ a.entry.provider.params.length = 3 + (o.keys a.keys).length := by
  unfold entry
  cases a.code <;> refine ⟨rfl,?_⟩ <;>
    simp only [Lowering.entry,Script.entry,Script.provider,transform,params,List.length_cons] <;> omega

namespace Relink

theorem admission {strict : Bool} (r : Relink s name limit o strict) (n : Nat) (budget : Budget) :
    r.before.build.entry.admitted [n] budget → r.after.build.entry.admitted [n] budget :=
  (Plugin.Entry.covers_sound r.paid).2.2 _ _

theorem keys {strict : Bool} (r : Relink s name limit o strict) :
    r.after.build.keys = r.before.build.keys := by
  have args := (Procedure.replaces_sound r.contract).2.1
  exact Option.some.inj (r.after.build.layoutOk.symm.trans
    ((congrArg arguments args).trans r.before.build.layoutOk))

theorem identical (r : Relink s name limit o true) (xs args : List Word)
    (arity : r.before.build.keys.length = args.length)
    (fuel space depth spare : Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    r.before.build.entry.run [xs] (fuel::space::depth::o.words spare args) b calls host =
      r.after.build.entry.run [xs] (fuel::space::depth::o.words spare args) b calls host := by
  obtain ⟨one,count⟩ := r.before.build.shape
  exact (r.same rfl).run _ _ _ _ _ one.symm (by simp only [count,o.arity spare arity,List.length_cons]; omega)

/-- The strict check covers the owner's exact usage, including
denials, before any transport or publication quota is chosen. -/
theorem request_eq (r : Relink s name limit o true) (xs args : List Word)
    (arity : r.before.build.keys.length = args.length)
    (fuel space depth spare : Word) (room : spare.toNat ≤ o.bound) (len : xs.length ≤ limit) (fits : xs.length < 2^32) :
    r.before.build.request xs args arity fuel space depth spare =
      r.after.build.request xs args ((congrArg List.length r.keys).trans arity) fuel space depth spare := by
  obtain ⟨one,count⟩ := r.before.build.shape
  have raw := (r.same rfl).offer [xs] (fuel::space::depth::o.words spare args) one.symm
    (by change _ = r.before.build.entry.provider.params.length; simp only [count,o.arity spare arity,List.length_cons]; omega)
  have left := r.before.build.offer xs args arity fuel space depth spare room len fits
  have right := r.after.build.offer xs args ((congrArg List.length r.keys).trans arity)
    fuel space depth spare room len fits
  simp only [Plugin.Entry.service] at raw
  rw [raw,r.format,right] at left
  exact Option.map_injective (fun _ _ h => Option.some.inj h) left.symm

end Relink
end Lorenz.Owner
