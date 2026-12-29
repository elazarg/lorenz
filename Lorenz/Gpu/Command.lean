import Lorenz.Gpu.Validate
import Lorenz.Wasm.Suggest
import Lorenz.Project

/-! GPU commands never launch a kernel. Reports concern the selected
entry point and the allocation assumptions in the supplied profile. -/
namespace Lorenz.Gpu.Command

def summary (p : Modules.Project) (msg : String) :=
  String.intercalate "\n" (msg :: p.jobs.map Job.describe)

private def loadProfile (path : String) : IO (Except String Profile) := do
  let src ← Modules.readText path
  return do
    let tokens ← Scalar.lex (← src)
    let (p,_) ← Parse.profile.run tokens
    pure p

private def loadImage (path : System.FilePath) : IO (Except String ByteArray) := do
  try
    let stat ← path.metadata
    if stat.type != .file then return .error "expected a regular GPU code object"
    if stat.byteSize.toNat > Elf.maxBytes then return .error "GPU code object too large"
    let bytes ← IO.FS.withFile path .read fun h => h.read (Elf.maxBytes+1).toUSize
    if bytes.size != stat.byteSize.toNat then return .error "incomplete GPU code object read"
    return .ok bytes
  catch _ => return .error s!"cannot read '{path}'"

def find (root : Modules.Project) (name : String) : Except String Job := do
  let some j := root.jobs.find? (·.helper.name == name)
    | throw s!"no GPU request for '{name}' in this file"
  return j

private def usage := "lorenz gpu FILE FN [--inspect|--certify IMAGE.hsaco [--profile FILE] [--suggest]]"

def run (job : Job) (args : List String) : IO (Except String String) := do
  if args.isEmpty then return .ok job.describe
  let [mode,file] := args.take 2 | return .error usage
  if mode != "--inspect" && mode != "--certify" then return .error usage
  let mut p := none
  let opts := args.drop 2
  let suggest := opts.contains "--suggest"
  if suggest && mode != "--certify" then return .error "--suggest requires --certify"
  match opts.erase "--suggest" with
  | [] => pure ()
  | ["--profile",path] =>
    match ← loadProfile path with
    | .error e => return .error e
    | .ok profile => p := some profile
  | _ => return .error usage
  let bytes ← loadImage file
  return do
    let image ← bytes
    if mode == "--certify" then
      let c ← Native.validate job p image
      let msg := "certified native map\n" ++ job.launch ++ "\n" ++ c.toInspection.describe
      unless suggest do return msg
      let some (t,_) := (Wasm.Kernel.reify Scalar.Term.var c.code.value.expr).run 1048576
        | throw "cannot recover native expression"
      let advice ← Wasm.Kernel.suggest job.helper t.val
      return msg ++ "\n" ++ advice.clauses
    let r ← inspect job p image
    return "resource declarations fit (instructions unchecked)\n" ++ r.describe

end Lorenz.Gpu.Command
