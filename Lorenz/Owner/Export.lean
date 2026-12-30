import Lorenz.Owner.ExtendCompile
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
  | extend
  deriving DecidableEq

def Format.name : Format → String
  | .append => "append-v1"
  | .rewrite false => "rewrite-v1"
  | .rewrite true => "rewrite-v2"
  | .extend => "extend-v1"

def Format.arguments : Format → Fields → Option (List String)
  | .extend => fun
    | (_, .buffer)::tail => Owner.arguments tail
    | _ => none
  | _ => Owner.arguments

def Format.result : Format → Fields → Bool
  | .extend => fun
    | [dst,(_, .buffer)] => allowedResult [dst]
    | _ => false
  | _ => allowedResult

def Format.keys (o : Origin) : Format → List String → List String
  | .extend => Extend.keys o
  | _ => o.keys

/-- All implementations arise from the same projection. The choice also
determines which input words the host has to place in guest memory. -/
inductive Lowering (p : Plan) (keys : List String) (limit : Nat) (o : Origin) where
  | append (s : Script) (generated : planScript p keys limit o = some s)
  | rewrite (b : Change) (safe : keys.all Loan.Measured.safeName)
      (generated : changes p keys limit o = some b)
  | extend (b : Change) (safe : keys.all Loan.Measured.safeName)
      (generated : Extend.changes p keys limit o = some b)

namespace Lowering
variable {p : Plan} {keys : List String} {limit : Nat} {o : Origin}

def entry : Lowering p keys limit o → Plugin.Entry
  | .append s _ => s.improve.entry (params (o.keys keys)) limit
  | .rewrite b .. => transform b (o.keys keys) limit
  | .extend b .. => transform b (Extend.keys o keys) limit

def format : Lowering p keys limit o → Format
  | .append .. => .append
  | .rewrite b .. => .rewrite b.retains
  | .extend .. => .extend

theorem within (a : Lowering p keys limit o) {n : Nat} {b : Budget}
    (paid : a.entry.admitted [n] b) : n ≤ limit := by
  have h := (Plugin.Entry.admitted_iff _ _ _).mp paid
  cases a <;> simpa [Plugin.Within, Plugin.span, entry, Script.entry, transform] using h.1

end Lowering

structure Artifact (p : Procedure) (limit : Nat) (o : Origin) where
  keys : List String
  source : Witness (layout p.params).measure (layout p.body.ys).measure p.invoke.code
  code : Lowering source.plan keys limit o
  layoutOk : code.format.arguments p.params = some keys
  resultOk : code.format.result p.body.ys
  unique : Distinct (code.format.keys o keys)

def Artifact.entry {p limit o} (a : Artifact p limit o) := a.code.entry

def Artifact.format {p limit o} (a : Artifact p limit o) := a.code.format

def generate (p : Procedure) (limit : Nat) (o : Origin) : Except String (Artifact p limit o) := do
  let some w := p.invoke.owner?
    | throw s!"unsupported operation in owning procedure '{p.key}'"
  unless w.plan.fits do throw "inconclusive: owning procedure exceeds 32768 symbolic visits"
  match h : arguments p.params with
  | some keys =>
    if resultOk : allowedResult p.body.ys then
      if unique : Distinct (o.keys keys) then
        match generated : planScript w.plan keys limit o with
        | some script =>
          unless script.fits do throw "inconclusive: expanded owner expressions exceed 32768 nodes"
          return ⟨keys,w,.append script generated,h,resultOk,unique⟩
        | none =>
          if safe : keys.all Loan.Measured.safeName then
            match made : changes w.plan keys limit o with
            | some body => return ⟨keys,w,.rewrite body safe made,h,resultOk,unique⟩
            | none => throw s!"unsupported operation in '{p.key}' or expansion exceeds the owner scalar fragment and budget"
          throw "an owner argument conflicts with a scan register"
      throw "duplicate owner input names"
    throw "--owner expects one array or (array | array) result"
  | none =>
    match h₂ : Format.extend.arguments p.params with
    | none => throw "--owner expects one or two arrays followed by word arguments"
    | some keys =>
      if resultOk : Format.extend.result p.body.ys then
        if unique : Distinct (Extend.keys o keys) then
          if safe : keys.all Loan.Measured.safeName then
            match made : Extend.changes w.plan keys limit o with
            | some body => return ⟨keys,w,.extend body safe made,h₂,resultOk,unique⟩
            | none => throw s!"cannot lower '{p.key}' to a stream appending to the first array with the second unchanged"
          throw "an owner argument conflicts with a scan register"
        throw "duplicate owner input names"
      throw "--owner expects a destination array or (array | array), then the source array"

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
