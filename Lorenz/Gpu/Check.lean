import Lorenz.Gpu.Contract
import Lorenz.Gpu.ElfProof

/-!
# Checking a resource request against one linked GPU object

An Inspection justifies the launch shape, file contents and the
comparison of the recorded resource amounts against the request. The
meaning of the native instructions is a separate obligation.
-/
namespace Lorenz.Gpu

def Elf.Image.metric (im : Elf.Image) : Metric → Nat
  | .vgprs => im.kernel.vgprs | .sgprs => im.kernel.sgprs
  | .groupBytes => im.kernel.groupBytes | .privateBytes => im.kernel.privateBytes
  | .vgprSpills => im.vgprSpills | .sgprSpills => im.sgprSpills
  | .codeBytes => im.code.size

def Job.allocation (j : Job) (k : Kernel) : Option Profile → Prop
  | none => j.resident = none
  | some p => j.shape.Feasible k p (j.resident.getD 1)

instance (j k p) : Decidable (Job.allocation j k p) := by
  cases p <;> unfold Job.allocation <;> infer_instance

structure Inspection (j : Job) (p : Option Profile) (bytes : ByteArray) where
  image : Elf.Image
  read : Elf.decode bytes = .ok image
  arity : image.arity = j.helper.params.length
  threads : image.threads = j.shape.threads
  caps : ∀ c ∈ j.caps, image.metric c.1 ≤ c.2
  fits : j.allocation image.kernel p

variable {j : Job} {p : Option Profile} {bytes : ByteArray}

theorem Inspection.linked (r : Inspection j p bytes) :
    r.image.Linked bytes ∧ r.image.Reported bytes :=
  Elf.decode_linked r.read

def Inspection.describe (r : Inspection j p bytes) : String :=
  let im := r.image
  let amounts := String.intercalate " " (metrics.map fun k => s!"{k.name}={im.metric k}")
  let w := j.shape.waves im.kernel.waveSize
  let summary := s!"gfx90a {j.helper.name} threads={im.threads} wave_size={im.kernel.waveSize} " ++
    s!"waves_per_group={w} {amounts}"
  match p with
  | none => summary
  | some profile =>
    let n := j.shape.residency im.kernel profile
    summary ++ s!"\nprofile resident_groups={n}\nper group {(j.shape.perGroup im.kernel profile).describe}"

/-- If a device profile is supplied, the reservation includes at least
one whole group even when no explicit minimum was requested. -/
theorem Inspection.required {profile : Profile} (r : Inspection j (some profile) bytes) :
    0 < j.resident.getD 1 ∧ j.resident.getD 1 ≤ j.shape.residency r.image.kernel profile :=
  Shape.feasible_iff.mp r.fits

private def unmet (j : Job) (im : Elf.Image) : String :=
  let issues := j.caps.filterMap fun (k,n) =>
    if im.metric k > n then some s!"{k.name}={im.metric k} exceeds {n}" else none
  String.intercalate ", " issues

def inspect (j : Job) (p : Option Profile) (bytes : ByteArray) :
    Except String (Inspection j p bytes) := do
  match e : Elf.decode bytes with
  | .error msg => throw msg
  | .ok im =>
    if arity : im.arity = j.helper.params.length then
      if threads : im.threads = j.shape.threads then
        if caps : ∀ c ∈ j.caps, im.metric c.1 ≤ c.2 then
          if ok : j.allocation im.kernel p then return ⟨im,e,arity,threads,caps,ok⟩
          let some prof := p | throw "resident_groups requires a device --profile"
          let n := j.shape.residency im.kernel prof
          throw s!"profile fits {n} resident groups, need {j.resident.getD 1}"
        throw (unmet j im)
      throw s!"kernel requires {im.threads} threads per group, expected {j.shape.threads}"
    throw s!"kernel reads {im.arity} arrays, expected {j.helper.params.length}"

end Lorenz.Gpu
