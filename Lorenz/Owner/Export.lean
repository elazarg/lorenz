import Lorenz.Owner.Apply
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

structure Artifact (p : Procedure) (limit : Nat) where
  keys : List String
  layoutOk : arguments p.params = some keys
  resultOk : allowedResult p.body.ys
  unique : Distinct keys
  source : Witness (layout p.params).measure (layout p.body.ys).measure p.invoke.code
  script : Script
  generated : planScript source.plan keys limit = some script

def Artifact.entry {p limit} (a : Artifact p limit) := a.script.improve.entry (params a.keys) limit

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
        | none => throw s!"unsupported or oversized operation in '{p.key}' within the owner scalar fragment and budget"
        | some script =>
          unless script.fits do throw "inconclusive: expanded owner expressions exceed 32768 nodes"
          return ⟨keys,h,resultOk,unique,w,script,generated⟩
      throw "duplicate owner input names"
    throw "--owner expects one array or (array | array) result"

def target (root : Modules.Project) (name : String) (limit : Nat) : Except String Plugin.Entry := do
  unless root.tail.isEmpty do throw "--owner requires a library"
  let some p := root.procs.find? (·.key == name)
    | throw s!"unknown exported procedure '{name}'"
  return (← generate p limit).entry

end Lorenz.Owner
