import Lorenz.Gpu.Model
import Lorenz.ScalarParse

/-!
# Source obligations for a GPU map

A deployment request lives in the file that will launch the map. It refers
to an already elaborated word helper. Check the grid and payload now, keep
the machine limits open until there is a concrete implementation.
-/
namespace Lorenz.Gpu

/-- These units refer to one linked entry point. A VGPR count is per lane
and an SGPR count is per wave. Byte counts have different lifetimes. -/
inductive Metric where
  | vgprs | sgprs | groupBytes | privateBytes | vgprSpills | sgprSpills | codeBytes
  deriving DecidableEq, Repr

def Metric.name : Metric → String
  | .vgprs => "vgprs" | .sgprs => "sgprs"
  | .groupBytes => "group_bytes" | .privateBytes => "private_bytes"
  | .vgprSpills => "vgpr_spills" | .sgprSpills => "sgpr_spills"
  | .codeBytes => "code_bytes"

def metrics : List Metric :=
  [.vgprs,.sgprs,.groupBytes,.privateBytes,.vgprSpills,.sgprSpills,.codeBytes]

def Within (limit : Option Nat) (amount : Nat) : Prop :=
  amount ≤ limit.getD amount

instance (limit amount) : Decidable (Within limit amount) := by unfold Within; infer_instance

structure Payload where
  readBytes : Option Nat
  writeBytes : Option Nat
  steps : Option Nat
  deriving Repr

def Payload.Fits (p : Payload) (s : Shape) (h : Scalar.Helper) : Prop :=
  Within p.readBytes (s.readBytes h.params.length) ∧
  Within p.writeBytes s.writeBytes ∧ Within p.steps (s.items * h.cost)

instance (p s h) : Decidable (Payload.Fits p s h) := by unfold Payload.Fits; infer_instance

/-- A checked source description. Compilation owes the user every remaining
machine cap and any requested simultaneous group count. -/
structure Job where
  helper : Scalar.Helper
  shape : Shape
  payload : Payload
  caps : List (Metric × Nat)
  resident : Option Nat
  launchable : shape.Launchable
  within : payload.Fits shape helper
  possible : ∀ n, resident = some n → 0 < n ∧ n ≤ shape.groups

def Job.launch (j : Job) : String :=
  let s := j.shape
  let n := j.helper.params.length
  String.intercalate "\n" [
    s!"gpu {j.helper.name} inputs={n} items={s.items} threads={s.threads} groups={s.groups} idle={s.lanes-s.items}",
    s!"read_bytes={s.readBytes n} write_bytes={s.writeBytes} lorenz_steps<={s.items*j.helper.cost}"]

def Job.describe (j : Job) : String :=
  let obligations := j.caps.map (fun (k,v) => s!"{k.name}<={v}") ++
    j.resident.toList.map (fun k => s!"resident_groups>={k}")
  j.launch ++ "\n" ++ String.intercalate " " ("pending" :: "device" :: obligations)

namespace Parse
open Scalar.Parse

private abbrev Fields := List (String × Nat)

private def fields (exact upper lower : List String) : Parser Fields := do
  expect "{"
  let mut out : Fields := []
  for _ in [:(exact.length + upper.length + lower.length + 1)] do
    if ← accept "}" then return out.reverse
    let key ← name
    if (out.lookup key).isSome then throw s!"duplicate GPU field '{key}'"
    if upper.contains key then expect "<="
    else if lower.contains key then expect ">="
    else if !exact.contains key then throw s!"unknown GPU field '{key}'"
    out := (key, ← amount) :: out
    expect ";"
  throw "too many GPU fields"

private def required (fs : Fields) (key : String) : Parser Nat := do
  let some k := fs.lookup key | throw s!"missing GPU field '{key}'"
  return k

private def checkPayload (shape : Shape) (h : Scalar.Helper) (p : Payload) :
    Parser { _ok : Unit // p.Fits shape h } := do
  if ok : p.Fits shape h then return ⟨(),ok⟩
  let explain := fun (key : String) (actual cap : Nat) => s!"GPU {key}={actual} exceeds {cap}"
  let reads := shape.readBytes h.params.length
  if let some cap := p.readBytes then
    if reads > cap then throw (explain "read_bytes" reads cap)
  if let some cap := p.writeBytes then
    if shape.writeBytes > cap then throw (explain "write_bytes" shape.writeBytes cap)
  throw (explain "lorenz_steps" (shape.items * h.cost) (p.steps.getD 0))

private def job (helpers : List Scalar.Helper) : Parser Job := do
  let key ← name
  let some h := helpers.find? (·.name == key) | throw s!"unknown GPU word helper '{key}'"
  let fs ← fields ["items","threads"]
    (["read_bytes","write_bytes","lorenz_steps"] ++ metrics.map Metric.name) ["resident_groups"]
  let shape : Shape := ⟨← required fs "items",← required fs "threads"⟩
  if launch : shape.Launchable then
    let p : Payload := ⟨fs.lookup "read_bytes",fs.lookup "write_bytes",fs.lookup "lorenz_steps"⟩
    let checked ← checkPayload shape h p
    let resident := fs.lookup "resident_groups"
    if ok : 0 < resident.getD 1 ∧ resident.getD 1 ≤ shape.groups then
      let caps := metrics.filterMap fun k => (fs.lookup k.name).map (k,·)
      return ⟨h,shape,p,caps,resident,launch,checked.property, by
        intro n eq
        simpa only [eq,Option.getD_some] using ok⟩
    throw s!"GPU resident_groups must lie between 1 and {shape.groups}"
  if !(0 < shape.items && shape.items < 2^32) then throw "GPU items must fit a positive 32-bit word"
  if !(0 < shape.threads && shape.threads ≤ 1024) then throw "GPU threads must lie between 1 and 1024"
  throw "GPU grid exceeds 32 bits after rounding to whole groups"

def jobs (helpers : List Scalar.Helper) : Parser (List Job) := do
  let mut requests : List Job := []
  for _ in [:helpers.length+1] do
    unless ← accept "gpu" do return requests.reverse
    let j ← job helpers
    if requests.any (·.helper.name == j.helper.name) then
      throw s!"duplicate GPU request for '{j.helper.name}'"
    requests := j :: requests
  throw "too many GPU requests"

/-- Supplied separately by the caller. A source file cannot enlarge the
device's budget simply by changing its request. -/
def profile : Parser Profile := do
  expect "profile"
  let fs ← fields ["vgpr_granule","sgpr_granule","group_granule","private_granule",
    "groups","waves","vgpr_slots","sgpr_slots","private_bytes","group_bytes"] [] []
  let read := required fs
  let p : Profile := ⟨← read "vgpr_granule",← read "sgpr_granule",← read "group_granule",
    ← read "private_granule", ⟨← read "groups",← read "waves",← read "vgpr_slots",
      ← read "sgpr_slots",← read "private_bytes",← read "group_bytes"⟩⟩
  unless p.Valid do throw "GPU allocation granularities must be positive"
  unless (← get).isEmpty do throw "unexpected tokens after GPU profile"
  return p

end Parse
end Lorenz.Gpu
