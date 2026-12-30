import Lorenz.Wasm.Dispatch
import Lorenz.Wasm.Source
import Lorenz.Wasm.WordEmit
import Lorenz.Wasm.Suggest
import Lorenz.CLI
import Lorenz.Plugin.Encoding

/-! The compiler and independent certificate checker share budget syntax. -/
namespace Lorenz.Wasm.Command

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
    if axis = "request-ops" then
      return {← request review more with minimizeRequest := true}
    let some key := goals.find? (·.name == axis) | throw s!"unknown cost '{axis}'"
    let r ← request review more
    return {r with minimize := key}
  | "--receipt-bytes" :: n :: more => do
    let k ← CLI.natural "receipt byte count" n
    let r ← request review more
    if r.receiptBytes.isSome then throw "duplicate --receipt-bytes"
    return {r with receiptBytes := some k}
  | flag :: n :: more => do
    let some key := goals.find? (fun g => flag == "--" ++ g.name)
      | throw s!"unknown target option '{flag}'"
    let k ← CLI.natural key.name n
    let r ← request review more
    if (r.limits.lookup key).isSome then throw s!"duplicate {flag}"
    return {r with limits := (key,k) :: r.limits}
  | [flag] => throw s!"unknown or incomplete target option '{flag}'"

inductive QuoteFormat where
  | text | json | table
  deriving BEq

/-- Additional checks for one vector of lengths or a closed interval
for a single reader. Module-wide limits still cover every call. -/
structure Invocation where
  lengths : List Nat
  ops : Option Nat
  format : QuoteFormat := .text
  words : Option (List Word) := none

/-- Export name, maximum input length and optional maximum incoming spare. -/
abbrev OwnerRequest := String × Nat × Option Nat

structure SweepRequest where
  parameter : String
  count : Nat
  limit : Option Nat := none

structure Options where
  word : Option String
  result : Option Nat
  search : Request
  candidates : List String
  suggest : Bool
  fromHeader : Bool := false
  invocation : Option Invocation := none
  owner : Option OwnerRequest := none
  packing : Plugin.Packing := .words
  sweep : Option SweepRequest := none

private def take (flag : String) (args : List String) : Except String (List String × Option String) := do
  let (before,after) := args.span (· != flag)
  if after.isEmpty then return (args,none)
  let _ :: value :: more := after | throw s!"missing argument after {flag}"
  if value == flag || more.contains flag then throw s!"duplicate {flag}"
  if value.isEmpty || value.startsWith "--" then throw s!"missing argument after {flag}"
  return (before ++ more,some value)

/-- Select the same single-stage layout for a generated trace and a build. -/
def takePacking (args : List String) : Except String (List String × Plugin.Packing) := do
  let mut packing := Plugin.Packing.words
  for mode in [Plugin.Packing.bytes,.byteInput] do
    if let some flag := mode.flag then
      if args.count flag > 1 then throw s!"duplicate {flag}"
      if args.contains flag then
        if packing != .words then throw "choose --packed or --byte-input"
        packing := mode
  return ((packing.flag.map args.erase).getD args,packing)

private def takeSweep (args : List String) : Except String (List String × Option SweepRequest) := do
  let (before,after) := args.span (· != "--sweep")
  if after.isEmpty then return (args,none)
  if after.tail.contains "--sweep" then throw "duplicate --sweep"
  let _ :: param :: raw :: rest := after | throw "expected --sweep PARAM COUNT"
  if param.isEmpty || param.startsWith "--" || raw.startsWith "--" then
    throw "expected --sweep PARAM COUNT"
  let count ← CLI.natural "sweep count" raw
  if count < 1 || count > 256 then throw "sweep count must be between 1 and 256"
  return (before ++ rest,some { parameter := param, count })

def parse (review : Bool) (args : List String) : Except String Options := do
  let (args,resume) ← take "--resume" args
  let mut rest := args
  let mut extra := []
  for _ in [:9] do
    let (before,after) := rest.span (· != "--candidate")
    if after.isEmpty then break
    if review then throw "--candidate only applies when generating code"
    if extra.length == 8 then throw "at most eight external candidates"
    let _ :: path :: tail := after | throw "missing path after --candidate"
    if path.startsWith "--" || path.isEmpty then throw "missing path after --candidate"
    extra := path :: extra
    rest := before ++ tail
  let fromHeader := rest.contains "--from-header"
  if rest.count "--from-header" > 1 then throw "duplicate --from-header"
  let (args,series) ← takeSweep (rest.erase "--from-header")
  let (args,word) ← take "--word" args
  if series.isSome && word.isNone then throw "--sweep requires --word"
  if fromHeader && word.isSome then throw "--from-header requires a named pool, incompatible with --word"
  let (args,procName) ← take "--owner" args
  let (args,capacity) ← take "--upto" args
  if resume.isSome && procName.isNone then throw "--resume requires --owner"
  let owner ← match procName,capacity with
    | none,none => pure none
    | none,some _ => throw "--upto requires --owner"
    | some _,none => throw "--owner requires --upto MAX_INPUT"
    | some key,some n => do
      if word.isSome || fromHeader then throw "--owner requires a procedure library"
      let spare ← resume.mapM fun raw =>
        (CLI.parseWord raw).mapError (fun msg => s!"--resume {msg}")
      pure (some (key,(← CLI.parseWord n).toNat,spare.map BitVec.toNat))
  let (args,sizes) ← take "--lengths" args
  let (args,values) ← take "--words" args
  let (args,budget) ← take "--request-ops" args
  let json := args.contains "--quote-json"
  if args.count "--quote-json" > 1 then throw "duplicate --quote-json"
  if json && (!review || sizes.isNone) then throw "--quote-json requires certify with --lengths"
  let table := args.contains "--quote-table"
  if args.count "--quote-table" > 1 then throw "duplicate --quote-table"
  if table && (!review || sizes.isNone) then throw "--quote-table requires certify with --lengths"
  if table && json then throw "choose --quote-json or --quote-table"
  if table && budget.isSome then throw "--request-ops is for a single request, use --ops with --quote-table"
  let args := (args.erase "--quote-json").erase "--quote-table"
  let ops ← budget.mapM (CLI.natural "request operation limit")
  let sweep := series.map fun s => {s with limit := ops}
  let mut invocation := none
  if let some raw := sizes then
    if word.isSome || fromHeader then throw "--lengths requires a plugin"
    let ns := (← CLI.parseArray raw).data.map BitVec.toNat
    let words ← values.mapM fun csv => return (← CLI.parseArray csv).data
    if table then
      let [n] := ns | throw "--quote-table requires a single reader length"
      if n > 65536 then throw "--quote-table length exceeds 65536"
    let format := if table then .table else if json then .json else .text
    invocation := some ⟨ns,ops,format,words⟩
  else if values.isSome then throw "--words requires --lengths"
  else if budget.isSome && sweep.isNone then throw "--request-ops requires --lengths or --sweep"
  let (args,bound) ← take "--result" args
  let mut result := none
  if let some n := bound then
    if word.isNone then throw "--result requires --word"
    result := some (← CLI.parseWord n).toNat
  let suggest := args.contains "--suggest"
  if suggest && word.isNone then throw "--suggest requires --word"
  if args.count "--suggest" > 1 then throw "duplicate --suggest"
  let (args,packing) ← takePacking (args.erase "--suggest")
  if let some flag := packing.flag then
    if word.isSome || owner.isSome || fromHeader then
      throw s!"{flag} requires a single-stage plugin"
  let search ← request review args
  if search.minimizeRequest && invocation.isNone && sweep.isNone then
    throw "--min request-ops requires --lengths or --sweep"
  if word.isSome && search.receiptBytes.isSome then throw "--receipt-bytes requires a pool"
  if search.baseline && !extra.isEmpty then throw "choose --baseline or --candidate"
  return ⟨word,result,search,extra.reverse,suggest,fromHeader,invocation,owner,packing,sweep⟩

structure Result where
  message : String
  bytes : ByteArray

def report {spec req} (s : Solution spec req) (kind : String) (list : Bool)
    (sweep : Option Sweep := none) : Result :=
  let describe := fun (a : Artifact spec) => match sweep with
    | none => a.describe
    | some t => s!"{a.describe} request_ops={t.ops a.checked}"
  let alternatives := if list then
    (s.frontier.filter (fun a => decide (a.bill ≠ s.best.bill))).map fun a => "alternative " ++ describe a
    else []
  let heading := s!"certified {kind} {describe s.best}"
  ⟨String.intercalate "\n" (heading :: alternatives),s.best.bytes⟩

def poolSolution (p : Verify.Program) (req : Request) (input : Option ByteArray)
    (submitted : List Proposal) : Except String (Solution (Pool.spec p) req) := do
  let t ← Pool.partition p
  let s ← Pool.solveFull t req input submitted
  -- The source table detects all-denial for externally submitted code too,
  -- including a module with unused receipts. See Table.allDenied_run_iff.
  if t.allDenied then
    return {s with best := {s.best with label := s.best.label ++ " all-denial"}}
  return s

def pool (p : Verify.Program) (opt : Options) (list : Bool) (input : Option ByteArray)
    (submitted : List Proposal) : Except String Result := do
  if let some flag := opt.packing.flag then throw s!"{flag} requires a single-stage plugin"
  if opt.invocation.isSome then throw "--lengths requires a plugin"
  if opt.fromHeader then throw "--from-header requires a named pool with explicit steps, cells and frames"
  let s ← poolSolution p opt.search input submitted
  return report s "pool" list

def namedPool {root} (p : Named.Parsed root) (opt : Options) (limits : Option Store.Spending)
    (check : Unit → Except String { _msg : String // p.Honors })
    (list : Bool) (input : Option ByteArray) (submitted : List Proposal) : Except String Result := do
  if let some flag := opt.packing.flag then throw s!"{flag} requires a single-stage plugin"
  if opt.invocation.isSome then throw "--lengths requires a plugin"
  if opt.fromHeader then
    let d ← Pool.deployFromHeader p opt.search limits check fun start => do
      let t ← Pool.partitionFrom p.block.code start
      Pool.solveFrom t opt.search input submitted
    return report d.solution s!"pool from-header cells>={d.claim.budget.cells} (smaller pools denied)" list
  let d ← Pool.deploy p opt.search limits check
    (fun _ => poolSolution p.block.code opt.search input submitted)
  return report d.solution "pool" list

def word (h : Scalar.Helper) (opt : Options) (list : Bool) (input : Option ByteArray)
    (submitted : List Proposal) : Except String Result := do
  let sweep ← opt.sweep.mapM fun param => do
    let some slot := h.params.idxOf? param.parameter
      | throw s!"unknown sweep parameter '{param.parameter}' in '{h.name}'"
    return ({slot, count := param.count, limit := param.limit} : Sweep)
  let s ← Kernel.compile h opt.search opt.result input submitted sweep
  let upper := (Kernel.feedback s.best.checked).val
  let label := s!"word {h.name} result<={upper} lorenz_steps<={h.cost}"
  let scope := (opt.sweep.map fun p => s!" sweep={p.parameter} calls={p.count}").getD ""
  let out := report s (label ++ scope) list sweep
  unless opt.suggest do return out
  let advice ← Kernel.fromModule s.best.checked
  return {out with message := out.message ++ "\n" ++ advice.clauses}

/-- A host can send the exact bytes it will instantiate. Streams may
return partial chunks. Read through EOF while enforcing the file limit. -/
def readStdin : IO (Except String ByteArray) := do
  try
    let input ← IO.getStdin
    let mut bytes := ByteArray.empty
    repeat
      let chunk ← input.read 65536
      if chunk.isEmpty then return .ok bytes
      if bytes.size + chunk.size > maxModuleBytes then
        return .error "WebAssembly module too large"
      bytes := bytes ++ chunk
  catch _ => return .error "cannot read WebAssembly module from standard input"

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

end Lorenz.Wasm.Command
