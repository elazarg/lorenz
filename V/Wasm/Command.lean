import V.Wasm.Dispatch
import V.Wasm.WordEmit
import V.CLI

/-! The compiler and independent certificate checker share budget syntax. -/
namespace V.Wasm.Command

private def request (review : Bool) : List String → Except String Request
  | [] => pure {}
  | "--baseline" :: more => do
    if review then throw "--baseline only applies when generating code"
    let r ← request review more
    if r.baseline then throw "duplicate --baseline"
    return {r with baseline := true}
  | "--min" :: axis :: more => do
    if review then throw "--min only applies when generating code"
    if more.contains "--min" then throw "duplicate --min"
    let some key := goals.find? (·.name == axis) | throw s!"unknown cost '{axis}'"
    let r ← request review more
    return {r with minimize := key}
  | flag :: n :: more => do
    let some key := goals.find? (fun g => flag == "--" ++ g.name)
      | throw s!"unknown target option '{flag}'"
    let k ← CLI.natural key.name n
    let r ← request review more
    if (r.limits.lookup key).isSome then throw s!"duplicate {flag}"
    return {r with limits := (key,k) :: r.limits}
  | [flag] => throw s!"unknown or incomplete target option '{flag}'"

structure Options where
  word : Option String
  result : Option Nat
  search : Request

private def take (flag : String) (args : List String) : Except String (List String × Option String) := do
  let (before,after) := args.span (· != flag)
  if after.isEmpty then return (args,none)
  let _ :: value :: more := after | throw s!"missing argument after {flag}"
  if more.contains flag then throw s!"duplicate {flag}"
  return (before ++ more,some value)

def parse (review : Bool) (args : List String) : Except String Options := do
  let (args,word) ← take "--word" args
  let (args,bound) ← take "--result" args
  let mut result := none
  if let some n := bound then
    if word.isNone then throw "--result requires --word"
    result := some (← CLI.parseWord n).toNat
  return ⟨word,result,← request review args⟩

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

def word (h : Scalar.Helper) (opt : Options) (list : Bool) (input : Option ByteArray) :
    Except String Result := do
  let s ← Kernel.compile h opt.search opt.result input
  let upper := (Kernel.feedback s.best.checked).val
  let label := s!"word {h.name} result<={upper} v_steps<={h.cost}"
  return report s label list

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
