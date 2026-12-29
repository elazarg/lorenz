import V.Wasm.Dispatch
import V.CLI

/-! The compiler and independent certificate checker share budget syntax. -/
namespace V.Wasm.Command

def parse (review : Bool) : List String → Except String Request
  | [] => pure {}
  | "--baseline" :: more => do
    if review then throw "--baseline only applies when generating code"
    let r ← parse review more
    if r.baseline then throw "duplicate --baseline"
    return {r with baseline := true}
  | "--min" :: axis :: more => do
    if review then throw "--min only applies when generating code"
    if more.contains "--min" then throw "duplicate --min"
    let some key := goals.find? (·.name == axis) | throw s!"unknown cost '{axis}'"
    let r ← parse review more
    return {r with minimize := key}
  | flag :: n :: more => do
    let some key := goals.find? (fun g => flag == "--" ++ g.name)
      | throw s!"unknown target option '{flag}'"
    let k ← CLI.natural key.name n
    let r ← parse review more
    if (r.limits.lookup key).isSome then throw s!"duplicate {flag}"
    return {r with limits := (key,k) :: r.limits}
  | [flag] => throw s!"unknown or incomplete target option '{flag}'"

structure Result where
  message : String
  bytes : ByteArray

def report {spec req} (s : Solution spec req) (kind : String) (list : Bool) : Result :=
  let alternatives := if list then
    (s.frontier.filter (fun a => decide (a.bill ≠ s.best.bill))).map fun a => "alternative " ++ a.describe
    else []
  let heading := s!"certified {kind} {s.best.describe}"
  ⟨String.intercalate "\n" (heading :: alternatives),s.best.bytes⟩

def pool (p : Verify.Program) (req : Request) (list : Bool) (input : Option ByteArray) :
    Except String Result := do
  let t ← Pool.partition p
  let s ← match input with
  | none => Pool.compile t req
  | some bytes => solve req [⟨"binary",bytes⟩] (Pool.validate t)
  return report s "pool" list

def read (path : System.FilePath) : IO (Except String ByteArray) := do
  try
    let stat ← path.metadata
    if stat.type != .file then return .error "expected a regular .wasm file"
    if stat.byteSize.toNat > maxModuleBytes then return .error "WebAssembly module too large"
    let bytes ← IO.FS.withFile path .read fun h => h.read (maxModuleBytes+1).toUSize
    if bytes.size != stat.byteSize.toNat then return .error "incomplete WebAssembly module read"
    return .ok bytes
  catch _ => return .error s!"cannot read '{path}'"

def write (path : System.FilePath) (out : Result) : IO (Except String String) := do
  try
    IO.FS.withFile path .writeNew fun h => do
      h.write out.bytes
      h.flush
    return .ok out.message
  catch
    | .alreadyExists .. => return .error s!"output '{path}' exists, choose a new file"
    | e => return .error s!"cannot write '{path}': {e}"

end V.Wasm.Command
