import Lorenz.Proof.Source
import Lorenz.Gpu.Command
import Lorenz.Gpu.Certified

/-!
# From Lorenz source text to a native map

The machine-code check is reusable across linked wrappers. The wrapper
must still pass inspection for the same job, expose the identical code
bytes and agree with the decoded ABI and register footprint.
-/
namespace Lorenz.Named.Source
open Gpu Gpu.Launch

/-- Fix the source texts, chosen request and bytes of the run symbol.
Keep the selected helper together with its declaration and proof. -/
structure GpuMap (src : Source) (name : String) (text : ByteArray) where
  root : Modules.Project
  resolved : src.project = some root
  job : Job
  found : Command.find root name = .ok job
  code : Native.Code
  decoded : Native.Read.decode text = .ok code
  arity : code.inputs = job.helper.params.length
  threads : code.index.width = job.shape.threads
  body : code.Implements job

/-- Check the actual source and instructions without making a claim about
their packaging. Use the same named job selection as the command line. -/
def gpuMap? (src : Source) (name : String) (text : ByteArray) :
    Option (GpuMap src name text) := do
  match resolved : src.project with
  | none => none
  | some root =>
    match found : Command.find root name with
    | .error _ => none
    | .ok j =>
      match decoded : Native.Read.decode text with
      | .error _ => none
      | .ok c =>
        if abi : c.inputs = j.helper.params.length ∧ c.index.width = j.shape.threads then
          match c.check j with
          | .ok proof => return ⟨root,resolved,j,found,c,decoded,abi.1,abi.2,proof.property⟩
          | .error _ => none
        else none

namespace GpuMap
variable {src : Source} {name : String} {text bytes : ByteArray} {p : Option Profile}
    (m : GpuMap src name text)

theorem selected : m.job ∈ m.root.jobs ∧ m.job.helper.name = name := by
  have found := m.found
  unfold Command.find at found
  cases eq : m.root.jobs.find? (·.helper.name == name) with
  | none => simp [eq,throw] at found
  | some job =>
    rw [eq] at found
    have same : job = m.job := Except.ok.inj found
    subst job
    have named := List.find?_some eq
    exact ⟨List.mem_of_find?_eq_some eq,eq_of_beq named⟩

/-- The output of the inspector is tied to the file by its type. The
arithmetic proof enters the native certificate only after matching both
the code slice and the resource declarations. -/
def attach (r : Inspection m.job p bytes) (linked : r.image.code = text)
    (abi : m.code.Compatible r.image) : Native.Certificate m.job p bytes :=
  m.body.attach r (by rw [linked,m.decoded]) abi

theorem linked_slice (r : Inspection m.job p bytes) (linked : r.image.code = text) :
    ∃ offset, offset + text.size ≤ bytes.size ∧
      bytes.extract offset (offset + text.size) = text := by
  obtain ⟨_,off,_,fits,_,_,_,_,eq,_⟩ := r.linked.1
  rw [linked] at fits eq
  exact ⟨off,fits,eq.symm⟩

/-- For every agreed wrapper, all input data and every enumeration of
the grid, the file itself realizes the source map and its resource caps. -/
theorem end_to_end (r : Inspection m.job p bytes) (linked : r.image.code = text)
    (abi : m.code.Compatible r.image) (x : Inputs m.job.shape m.job.helper)
    {lanes : List (Lane m.job.shape)} (order : lanes.Perm (grid m.job.launchable.1)) :
    ∃ events, Native.Accounted m.job p bytes x lanes events :=
  (m.attach r linked abi).end_to_end x order

end GpuMap
end Lorenz.Named.Source
