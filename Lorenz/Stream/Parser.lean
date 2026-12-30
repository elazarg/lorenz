import Lorenz.Scalar
import Lorenz.Stream.Budget
import Lorenz.Stream.Rows
import Lorenz.Stream.RowAccess
import Lorenz.Stream.RepeatRows

/-! Streams share the scalar lexer, word expressions and resolved helpers.
Readers resolve to fixed slots. Bindings introduced by a scan or probe are
local constants. Only explicitly declared state and local words are writable. -/
namespace Lorenz.Stream
open Scalar Scalar.Parse

private structure Scope where
  helpers : List Helper
  loans : List Loan.Func
  target : String
  readers : List String
  rows : RowLayout
  names : List String
  mutableWords : List String := []
  records : List String := []
  inScan : Bool := false
  rowCounts : Bool := true

private def Scope.fresh (s : Scope) (key : String) : Parser Unit := do
  if s.target == key || s.readers.contains key || s.names.contains key || s.records.contains key then
    throw s!"duplicate stream name '{key}'"

private def Scope.binder (s : Scope) : Parser (String × Scope) := do
  let key ← name
  s.fresh key
  return (key, { s with names := key :: s.names })

private def Scope.reader (s : Scope) (allowRows := false) : Parser (Nat × String) := do
  let key ← name
  let some i := s.readers.idxOf? key | throw s!"unknown stream reader '{key}'"
  if !allowRows && (s.rows.inputs.lookup i).isSome then
    throw s!"record reader '{key}' requires a forward record scan"
  return (i, key)

private def Scope.expr (s : Scope) := expression s.helpers s.names

private def Scope.writable (s : Scope) : Parser String := do
  let key ← path (← name)
  unless s.mutableWords.contains key do throw s!"'{key}' is not writable stream state"
  return key

private def fieldIndex (array : String) (fields : List String) : Parser (Option Nat) := do
  if fields.isEmpty then
    if (← get).head? == some "." then throw s!"array '{array}' has no named fields"
    return none
  unless ← accept "." do throw s!"record array '{array}' requires a field name"
  let field ← name
  let some k := fields.idxOf? field | throw s!"unknown field '{field}' of '{array}'"
  return some k

/-- The old word is visible only in the replacement expression. The
index and the hit destination use the surrounding scope. -/
private def Scope.update (s : Scope) : Parser Block := do
  let target ← name
  unless target == s.target do throw s!"update requires the stream destination '{s.target}'"
  expect "["
  let index ← s.expr
  expect "]"
  let field ← fieldIndex target s.rows.output
  expect "as"
  let (old,inner) ← s.binder
  expect "="
  let value ← inner.expr
  expect "into"
  let hit ← s.writable
  expect ";"
  if let some k := field then return RowAccess.update s.rows.output.length k index old value hit
  return .step (.update index old value hit)

/-- A single statement writes a whole record. The labels at the call site
must match the published field order, including fields with identical types. -/
private def Scope.output (s : Scope) (op : String) : Parser Block := do
  expect s.target
  if s.rows.output.isEmpty then
    let e ← s.expr
    expect ";"
    return .step (if op == "emit" then .emit e else .finish e)
  if op == "finish" then throw s!"cannot finish record output '{s.target}'"
  unless ← accept "{" do throw s!"record output '{s.target}' needs a labeled record"
  let mut body := Block.skip
  let mut first := true
  for field in s.rows.output do
    unless first do expect ","
    first := false
    let label ← pop
    unless label == field do throw s!"expected output field '{field}', found '{label}'"
    expect "="
    body := .seq body (.step (.emit (← s.expr)))
  expect "}"
  expect ";"
  return body

/-- A stream may borrow any immutable reader for a checked scalar
result. Reader arguments never alias the growing output. -/
private def Scope.call (s : Scope) : Parser ReadCall := do
  let fn ← name
  let some f := s.loans.find? (·.name == fn) | throw s!"unknown stream loan '{fn}'"
  if ro : f.readOnly = true then
    if one : f.readers = [] then
      if result : f.returnsWord = true then
        expect "("
        let (reader,_) ← s.reader
        let mut args := []
        for _ in f.params do
          expect ","
          args := (← s.expr) :: args
        expect ")"
        expect "into"
        let dest ← s.writable
        expect ";"
        return ⟨reader, f, Args.ofList args.reverse, dest, ro, one, result⟩
      throw s!"stream loan '{fn}' must return a word"
    throw s!"stream loan '{fn}' must take exactly one array"
  throw s!"stream loan '{fn}' requires a read-only array"

private def Scope.declare (s : Scope) (key : String) : Parser (Block × Scope) := do
  s.fresh key
  expect "="
  let init ← s.expr
  expect ";"
  return (.step (.assign key init),
    { s with names := key :: s.names, mutableWords := key :: s.mutableWords })

private def Scope.fields (s : Scope) : Parser (Block × Scope) := do
  let record ← name
  s.fresh record
  expect "{"
  let mut scope := { s with records := record :: s.records }
  let mut body := Block.skip
  for _ in [:65] do
    if ← accept "}" then return (body, scope)
    let (init, inner) ← scope.declare (record ++ "." ++ (← name))
    scope := inner
    body := .seq body init
  throw "more than 64 stream state fields"

/-- The private count is decremented before the body. For a full reverse
scan it is already the desired index. A limited scan also keeps a position
so the limit expression is evaluated just once, before any user writes. -/
private def indexed (depth i : Nat) (reader x : String) (backward : Bool)
    (limit : Option Expr) (body : Block) : Block :=
  let n := Expr.var ("len(" ++ reader ++ ")")
  let count := "$repeat" ++ toString depth
  let probe := fun key => Block.branch (.probe i (.var key) x) body .skip
  match limit with
  | none => .counted count n (probe count)
  | some cap =>
    let pos := "$index" ++ toString depth
    let start := Block.step (.assign pos (if backward then n else .lit 0))
    let move := Block.step (.assign pos (.bin (if backward then .sub else .add) (.var pos) (.lit 1)))
    let visit := if backward then move.seq (probe pos) else (probe pos).seq move
    .seq start (.counted count (.bin .min cap n) visit)

private def Scope.scan (s : Scope) (depth : Nat) : Parser ((Block → Block) × Scope) := do
  let (x,sx) ← s.binder
  let ordinal ← if ← accept "at" then do
    let k ← name
    sx.fresh k
    pure (some k)
  else pure none
  expect "in"
  -- Keep both keywords available as reader names. In "reverse limit n"
  -- the limit qualifies the reader named reverse. In "reverse limit {"
  -- the scan traverses the reader named limit backwards.
  let backward := match ← get with
    | "reverse" :: "limit" :: next :: _ =>
      next == "{" || (next == "limit" && s.readers.contains "limit")
    | "reverse" :: r :: _ => isName r
    | _ => false
  if backward then expect "reverse"
  let (i,reader) ← s.reader (allowRows := true)
  if let some fields := s.rows.inputs.lookup i then
    if backward || ["limit",","].contains ((← get).headD "") then
      throw s!"record reader '{reader}' requires a single forward scan without a limit"
    let keys := fields.map fun field => x ++ "." ++ field
    let inner := { s with names := ordinal.toList ++ keys ++ s.names, records := x :: s.records }
    return (Rows.scan depth i keys ordinal, inner)
  if ordinal.isSome then throw "'at' requires a record reader"
  let limit ← if ← accept "limit" then pure (some (← s.expr)) else pure none
  if backward || limit.isSome then
    if (← get).head? == some "," then throw "reverse and limit require a single reader scan"
    return (indexed depth i reader x backward limit, sx)
  unless ← accept "," do return (Block.scan (.each i x), sx)
  let (y,sy) ← sx.binder
  expect "in"
  let (j,_) ← s.reader
  unless ← accept "prefer" do return (Block.scan (.zip i j x y), sy)
  let prefer ← sy.expr
  expect "as"
  let (item,inner) ← s.binder
  return (Block.scan (.merge i j x y prefer item), inner)

private def Scope.test (s : Scope) : Parser ((Block → Block → Block) × Scope) := do
  -- A field or ordinal named index remains an ordinary word in tests.
  if let "index" :: _ :: "=" :: _ ← get then
    expect "index"
    let (x,sx) ← s.binder
    expect "="
    let e ← s.expr
    expect "in"
    if ← accept s.target then
      if let some k ← fieldIndex s.target s.rows.output then
        return (RowAccess.pending s.rows.output.length k e x,sx)
      return (RowAccess.pending 1 0 e x,sx)
    let (i,reader) ← s.reader (allowRows := true)
    let fields := (s.rows.inputs.lookup i).getD []
    if let some k ← fieldIndex reader fields then
      return (RowAccess.probe fields.length k i e x,sx)
    return (Block.branch (.probe i e x), sx)
  return (Block.branch (.cond (← s.expr)), s)

private def block : Nat → Scope → Bool → BranchForm → Parser Block
  | 0, _, _, _ => throw "stream blocks nested too deeply"
  | depth+1, s, result, form => do
    if form == .braced then expect "{"
    let mut scope := s
    let mut body := Block.skip
    for _ in [:257] do
      let op ← pop
      match op with
      | "}" =>
        if result then throw "stream needs a final word return"
        return body
      | "return" =>
        unless result do throw "unexpected stream return"
        let e ← scope.expr
        expect ";"
        expect "}"
        return .seq body (.step (.assign "$result" e))
      | "let" =>
        let (init,inner) ← scope.declare (← name)
        scope := inner
        body := .seq body init
      | "state" =>
        let (fields,inner) ← scope.fields
        scope := inner
        body := .seq body fields
      | "call" => body := .seq body (.call (← scope.call))
      | "set" =>
        let key ← scope.writable
        expect "="
        let e ← scope.expr
        expect ";"
        body := .seq body (.step (.assign key e))
      | "update" =>
        body := .seq body (← scope.update)
      | "emit" | "finish" =>
        body := .seq body (← scope.output op)
      | "break" =>
        unless scope.inScan do throw "stream break outside a scan"
        expect ";"
        body := .seq body (.step .stop)
      | "for" =>
        let (scan,inner) ← scope.scan depth
        let loop ← block depth { inner with inScan := true } false .braced
        body := .seq body (scan loop)
      | "repeat" =>
        let count ← scope.expr
        let loop ← block depth { scope with inScan := true } false .braced
        -- Nested loops have distinct depths. Siblings can reuse a private counter.
        let key := "$repeat" ++ toString depth
        let lower := if scope.rowCounts then Block.countedOn scope.readers else Block.counted
        body := .seq body (lower key count loop)
      | "if" =>
        let (branch,inner) ← scope.test
        let (yes,no) ← ifBranches (block depth inner false) (block depth scope false) .skip
        body := .seq body (branch yes no)
        if form == .elseIf then return body
      | t => throw s!"unexpected stream statement '{t}'"
    throw "more than 256 statements in a stream block"

private def labels (key : String) : Parser (List String) := do
  unless ← accept "{" do return []
  if ← accept "}" then throw s!"record '{key}' needs at least one field"
  let mut fields := []
  for _ in [:64] do
    let field ← name
    if fields.contains field then throw s!"duplicate field '{field}' in record '{key}'"
    fields := field :: fields
    if ← accept "}" then return fields.reverse
    expect ","
  throw s!"more than 64 fields in record '{key}'"

private def signature (target : String) : Parser (List String × List String × RowLayout) := do
  let output ← labels target
  let mut readers := []
  let mut params := []
  let mut inputs := []
  for _ in [:65] do
    if ← accept ")" then return (readers.reverse, params.reverse, ⟨inputs.reverse,output⟩)
    expect ","
    let kind ← pop
    let key ← name
    if key == target || readers.contains key || params.contains key then
      throw s!"duplicate stream parameter '{key}'"
    match kind with
    | "array" =>
      unless params.isEmpty do throw "stream readers must precede word parameters"
      let fields ← labels key
      unless fields.isEmpty do inputs := (readers.length, fields) :: inputs
      readers := key :: readers
    | "word" => params := key :: params
    | _ => throw "expected array or word stream parameter"
  throw "more than 64 stream parameters"

def parseFunc (helpers : List Helper) (loans : List Loan.Func := []) : Parser Func := do
  let fn ← name
  expect "("
  expect "mut"
  expect "array"
  let target ← name
  let (readers,params,rows) ← signature target
  let returnsWord ← accept "returns"
  if returnsWord then expect "word"
  let detailed := (← get).take 2 == ["budget", "infer"]
  let policy ← if detailed then do
    expect "budget"
    expect "infer"
    pure .infer
  else stepPolicy (Budget.ceiling readers)
  let width ← if let .publish _ := policy then do
    expect "width"
    pure (some (← Budget.ceiling readers))
  else pure none
  let sizes := readers.map fun r => "len(" ++ r ++ ")"
  let scope := { helpers, loans, target, readers, rows, names := params ++ sizes : Scope }
  let price (body : Block) : Except String Func := do
    let body := Rows.protect readers rows.inputs body
    let ⟨work,bySteps⟩ ← Budget.steps fn readers params body policy
    let ⟨output,byWidth⟩ ← Budget.width fn readers params body width
    if detailed then
      let w := Budget.readerWork work
      let o := Budget.readerWidth output
      return ⟨fn,target,readers,params,returnsWord,body,w.selected,o.selected,w.detail,o.detail,rows⟩
    return ⟨fn,target,readers,params,returnsWord,body,work,output,bySteps,byWidth,rows⟩
  let tokens ← get
  let body ← block 16 scope returnsWord .braced
  match price body with
  | .ok f => return f
  | .error message =>
    -- A published constant cap can cover the word countdown but not
    -- unbounded natural row counts. Retry that schedule only on a
    -- failed explicit contract. No parse or price error is waived.
    if width.isSome && tokens.contains "repeat" then
      set tokens
      let counted ← block 16 {scope with rowCounts := false} returnsWord .braced
      if let .ok f := price counted then return f
    throw message

/-- Enter just after the declaration keyword. Leave all following tokens intact. -/
def parse (helpers : List Helper) (tokens : List String) : Except String (Func × List String) :=
  (parseFunc helpers).run tokens

end Lorenz.Stream
