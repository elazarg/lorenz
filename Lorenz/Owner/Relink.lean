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

namespace Relink

theorem admission {strict : Bool} (r : Relink s name limit o strict) (n : Nat) (budget : Budget) :
    r.before.build.entry.admitted [n] budget → r.after.build.entry.admitted [n] budget :=
  (Plugin.Entry.covers_sound r.paid).2.2 _ _

theorem keys {strict : Bool} (r : Relink s name limit o strict) :
    r.after.build.keys = r.before.build.keys := by
  have args := (Procedure.replaces_sound r.contract).2.1
  have h : r.after.build.format.arguments r.after.proc.params = some r.after.build.keys :=
    r.after.build.layoutOk
  rw [← r.format,args] at h
  exact Option.some.inj (h.symm.trans r.before.build.layoutOk)

theorem identical (r : Relink s name limit o true) (x : Invocation)
    (arity : r.before.build.keys.length = x.args.length)
    (b : Budget) (calls : Nat) (host : List Word → Bool) :
    r.before.build.entry.run [x.input] (r.before.build.format.words o x) b calls host =
      r.after.build.entry.run [x.input] (r.after.build.format.words o x) b calls host := by
  rw [← r.format]
  exact (r.same rfl).run _ _ _ _ _ r.before.build.shape.1.symm (r.before.build.count x arity)

/-- Strict comparison covers both returned owners and the exact usage,
including denials before a publication quota is chosen. -/
theorem request_eq (r : Relink s name limit o true) (x : Invocation)
    (arity : r.before.build.keys.length = x.args.length) (valid : x.Valid limit o)
    (len : x.input.length ≤ limit) :
    r.before.build.request x arity =
      r.after.build.request x ((congrArg List.length r.keys).trans arity) := by
  have raw := (r.same rfl).offer [x.input] (r.before.build.format.words o x)
    r.before.build.shape.1.symm (r.before.build.count x arity)
  have left := r.before.build.offer x arity valid len
  have right := r.after.build.offer x ((congrArg List.length r.keys).trans arity) valid len
  simp only [Plugin.Entry.service] at raw
  rw [raw,r.format,right] at left
  exact Option.map_injective (fun _ _ h => Option.some.inj h) left.symm

end Relink
end Lorenz.Owner
