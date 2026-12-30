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
inductive Lowering (p : Plan) (keys : List String) (limit : Nat) where
  | append (s : Script) (generated : planScript p keys limit = some s)
  | rewrite (b : Change) (safe : keys.all Loan.Measured.safeName)
      (generated : changes p keys limit = some b)

namespace Lowering
variable {p : Plan} {keys : List String} {limit : Nat}

def entry : Lowering p keys limit → Plugin.Entry
  | .append s _ => s.improve.entry (params keys) limit
  | .rewrite b .. => transform b keys limit

def format : Lowering p keys limit → Format
  | .append .. => .append
  | .rewrite b .. => .rewrite b.retains

theorem within (a : Lowering p keys limit) {n : Nat} {b : Budget}
    (paid : a.entry.admitted [n] b) : n ≤ limit := by
  have h := (Plugin.Entry.admitted_iff _ _ _).mp paid
  cases a <;> simpa [Plugin.Within, Plugin.span, entry, Script.entry, transform] using h.1

end Lowering

structure Artifact (p : Procedure) (limit : Nat) where
  keys : List String
  layoutOk : arguments p.params = some keys
  resultOk : allowedResult p.body.ys
  unique : Distinct keys
  source : Witness (layout p.params).measure (layout p.body.ys).measure p.invoke.code
  code : Lowering source.plan keys limit

def Artifact.entry {p limit} (a : Artifact p limit) := a.code.entry

def Artifact.format {p limit} (a : Artifact p limit) := a.code.format

def generate (p : Procedure) (limit : Nat) : Except String (Artifact p limit) := do
  match h : arguments p.params with
  | none => throw "--owner expects one array followed by word arguments"
  | some keys => do
    if resultOk : allowedResult p.body.ys then
      if unique : Distinct keys then
        let some w := p.invoke.owner?
          | throw s!"unsupported operation in owning procedure '{p.key}'"
        unless w.plan.fits do throw "inconclusive: owning procedure exceeds 32768 symbolic visits"
        match generated : planScript w.plan keys limit with
        | some script =>
          unless script.fits do throw "inconclusive: expanded owner expressions exceed 32768 nodes"
          return ⟨keys,h,resultOk,unique,w,.append script generated⟩
        | none =>
          if safe : keys.all Loan.Measured.safeName then
            match made : changes w.plan keys limit with
            | some body => return ⟨keys,h,resultOk,unique,w,.rewrite body safe made⟩
            | none => throw s!"unsupported operation in '{p.key}' or expansion exceeds the owner scalar fragment and budget"
          throw "an owner argument conflicts with a scan register"
      throw "duplicate owner input names"
    throw "--owner expects one array or (array | array) result"

def withTarget {α : Type} (root : Modules.Project) (name : String) (limit : Nat)
    (use : {p : Procedure} → Artifact p limit → Except String α) : Except String α := do
  unless root.tail.isEmpty do throw "--owner requires a library"
  let some p := root.procs.find? (·.key == name)
    | throw s!"unknown exported procedure '{name}'"
  use (← generate p limit)

end Lorenz.Owner
