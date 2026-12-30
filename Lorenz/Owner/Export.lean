import Lorenz.Owner.Transform
import Lorenz.Project
import Lorenz.Owner.Limits
import Lorenz.Owner.Optimize

/-!
# Lower an exported procedure to an open entry

Reject any opaque operation or unsupported layout at the source
boundary. Each artifact carries the connection to the original
elaboration, including its call frame and dispatch.
-/
namespace Lorenz.Owner
open Named Static Store

def arguments : Fields → Option (List String)
  | (_, .buffer)::rest =>
    if rest.all (fun f => f.2 == .word) then some (rest.map Prod.fst) else none
  | _ => none

def allowedResult : Fields → Bool
  | [(_, .buffer)] | [(_, .sum .buffer .buffer)] => true
  | _ => false

inductive Format where
  | append
  | rewrite (retains : Bool)
  deriving DecidableEq

def Format.name : Format → String
  | .append => "append-v1"
  | .rewrite false => "rewrite-v1"
  | .rewrite true => "rewrite-v2"

def Format.read : Format → List Word → List Word → Option Observation
  | .append => decode
  | .rewrite retains => footer retains

/-- Both implementations arise from the same projection. The choice also
determines which input words the host has to place in guest memory. -/
inductive Lowering (p : Plan) (keys : List String) (limit : Nat) (o : Origin) where
  | append (s : Script) (generated : planScript p keys limit o = some s)
  | rewrite (b : Change) (safe : keys.all Loan.Measured.safeName)
      (generated : changes p keys limit o = some b)

namespace Lowering
variable {p : Plan} {keys : List String} {limit : Nat} {o : Origin}

def entry : Lowering p keys limit o → Plugin.Entry
  | .append s _ => s.improve.entry (params (o.keys keys)) limit
  | .rewrite b .. => transform b (o.keys keys) limit

def format : Lowering p keys limit o → Format
  | .append .. => .append
  | .rewrite b .. => .rewrite b.retains

theorem within (a : Lowering p keys limit o) {n : Nat} {b : Budget}
    (paid : a.entry.admitted [n] b) : n ≤ limit := by
  have h := (Plugin.Entry.admitted_iff _ _ _).mp paid
  cases a <;> simpa [Plugin.Within, Plugin.span, entry, Script.entry, transform] using h.1

end Lowering

structure Artifact (p : Procedure) (limit : Nat) (o : Origin) where
  keys : List String
  layoutOk : arguments p.params = some keys
  resultOk : allowedResult p.body.ys
  unique : Distinct (o.keys keys)
  source : Witness (layout p.params).measure (layout p.body.ys).measure p.invoke.code
  code : Lowering source.plan keys limit o

def Artifact.entry {p limit o} (a : Artifact p limit o) := a.code.entry

def Artifact.format {p limit o} (a : Artifact p limit o) := a.code.format

def generate (p : Procedure) (limit : Nat) (o : Origin) : Except String (Artifact p limit o) := do
  match h : arguments p.params with
  | none => throw "--owner expects one array followed by word arguments"
  | some keys => do
    if resultOk : allowedResult p.body.ys then
      if unique : Distinct (o.keys keys) then
        let some w := p.invoke.owner?
          | throw s!"unsupported operation in owning procedure '{p.key}'"
        unless w.plan.fits do throw "inconclusive: owning procedure exceeds 32768 symbolic visits"
        match generated : planScript w.plan keys limit o with
        | some script =>
          unless script.fits do throw "inconclusive: expanded owner expressions exceed 32768 nodes"
          return ⟨keys,h,resultOk,unique,w,.append script generated⟩
        | none =>
          if safe : keys.all Loan.Measured.safeName then
            match made : changes w.plan keys limit o with
            | some body => return ⟨keys,h,resultOk,unique,w,.rewrite body safe made⟩
            | none => throw s!"unsupported operation in '{p.key}' or expansion exceeds the owner scalar fragment and budget"
          throw "an owner argument conflicts with a scan register"
      throw "duplicate owner input names"
    throw "--owner expects one array or (array | array) result"

/-- Retain the selected export and the connection to the generated entry.
A provider comparison must check the same name on each side. -/
structure Selected (root : Modules.Project) (name : String) (limit : Nat) (o : Origin) where
  proc : Procedure
  build : Artifact proc limit o
  library : root.tail = []
  found : root.procs.find? (·.key == name) = some proc
  generated : generate proc limit o = .ok build

def target (root : Modules.Project) (name : String) (limit : Nat) (o : Origin) :
    Except String (Selected root name limit o) :=
  if empty : root.tail = [] then
    match found : root.procs.find? (·.key == name) with
    | none => .error s!"unknown exported procedure '{name}'"
    | some p =>
      match made : generate p limit o with
      | .error msg => .error msg
      | .ok a => .ok ⟨p,a,empty,found,made⟩
  else .error "--owner requires a library"

def withTarget {α : Type} (root : Modules.Project) (name : String) (limit : Nat) (o : Origin)
    (use : {p : Procedure} → Artifact p limit o → Except String α) : Except String α :=
  match target root name limit o with
  | .ok a => use a.build
  | .error msg => .error msg

end Lorenz.Owner
