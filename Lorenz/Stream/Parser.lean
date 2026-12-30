import Lorenz.Stream.Budget

/-! Streams share the scalar lexer, word expressions and resolved helpers.
Readers resolve to fixed slots. Bindings introduced by a scan or probe are
local constants. Only explicitly declared state and local words are writable. -/
namespace Lorenz.Stream
open Scalar Scalar.Parse

private structure Scope where
  helpers : List Helper
  target : String
  readers : List String
  names : List String
  mutableWords : List String := []
  records : List String := []
  inScan : Bool := false

private def Scope.fresh (s : Scope) (key : String) : Parser Unit := do
  if s.target == key || s.readers.contains key || s.names.contains key || s.records.contains key then
    throw s!"duplicate stream name '{key}'"

private def Scope.binder (s : Scope) : Parser (String × Scope) := do
  let key ← name
  s.fresh key
  return (key, { s with names := key :: s.names })

private def Scope.reader (s : Scope) : Parser Nat := do
  let key ← name
  let some i := s.readers.idxOf? key | throw s!"unknown stream reader '{key}'"
  return i

private def Scope.expr (s : Scope) := expression s.helpers s.names

private def Scope.writable (s : Scope) : Parser String := do
  let key ← path (← name)
  unless s.mutableWords.contains key do throw s!"'{key}' is not writable stream state"
  return key

/-- The old word is visible only in the replacement expression. The
index and the hit destination use the surrounding scope. -/
private def Scope.update (s : Scope) : Parser Act := do
  let target ← name
  unless target == s.target do throw s!"update requires the stream destination '{s.target}'"
  expect "["
  let index ← s.expr
  expect "]"
  expect "as"
  let (old,inner) ← s.binder
  expect "="
  let value ← inner.expr
  expect "into"
  let hit ← s.writable
  expect ";"
  return .update index old value hit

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

private def Scope.scan (s : Scope) : Parser (Scan × Scope) := do
  let (x,sx) ← s.binder
  expect "in"
  let i ← s.reader
  unless ← accept "," do return (.each i x, sx)
  let (y,sy) ← sx.binder
  expect "in"
  let j ← s.reader
  unless ← accept "prefer" do return (.zip i j x y, sy)
  let prefer ← sy.expr
  expect "as"
  let (item,inner) ← s.binder
  return (.merge i j x y prefer item, inner)

private def Scope.test (s : Scope) : Parser (Test × Scope) := do
  if ← accept "index" then
    let (x,sx) ← s.binder
    expect "="
    let e ← s.expr
    expect "in"
    return (.probe (← s.reader) e x, sx)
  return (.cond (← s.expr), s)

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
      | "set" =>
        let key ← scope.writable
        expect "="
        let e ← scope.expr
        expect ";"
        body := .seq body (.step (.assign key e))
      | "update" =>
        body := .seq body (.step (← scope.update))
      | "emit" | "finish" =>
        expect scope.target
        let e ← scope.expr
        expect ";"
        body := .seq body (.step (if op == "emit" then .emit e else .finish e))
      | "break" =>
        unless scope.inScan do throw "stream break outside a scan"
        expect ";"
        body := .seq body (.step .stop)
      | "for" =>
        let (source,inner) ← scope.scan
        let loop ← block depth { inner with inScan := true } false .braced
        body := .seq body (.scan source loop)
      | "repeat" =>
        let count ← scope.expr
        let loop ← block depth { scope with inScan := true } false .braced
        -- Nested loops have distinct depths. Siblings can reuse a private counter.
        body := .seq body (.counted ("$repeat" ++ toString depth) count loop)
      | "if" =>
        let (g,inner) ← scope.test
        let (yes,no) ← ifBranches (block depth inner false) (block depth scope false) .skip
        body := .seq body (.branch g yes no)
        if form == .elseIf then return body
      | t => throw s!"unexpected stream statement '{t}'"
    throw "more than 256 statements in a stream block"

private def signature (target : String) : Parser (List String × List String) := do
  let mut readers := []
  let mut params := []
  for _ in [:65] do
    if ← accept ")" then return (readers.reverse, params.reverse)
    expect ","
    let kind ← pop
    let key ← name
    if key == target || readers.contains key || params.contains key then
      throw s!"duplicate stream parameter '{key}'"
    match kind with
    | "array" =>
      unless params.isEmpty do throw "stream readers must precede word parameters"
      readers := key :: readers
    | "word" => params := key :: params
    | _ => throw "expected array or word stream parameter"
  throw "more than 64 stream parameters"

def parseFunc (helpers : List Helper) : Parser Func := do
  let fn ← name
  expect "("
  expect "mut"
  expect "array"
  let target ← name
  let (readers,params) ← signature target
  let returnsWord ← accept "returns"
  if returnsWord then expect "word"
  let policy ← stepPolicy (Budget.ceiling readers)
  let width ← if let .publish _ := policy then do
    expect "width"
    pure (some (← Budget.ceiling readers))
  else pure none
  let sizes := readers.map fun r => "len(" ++ r ++ ")"
  let body ← block 16 { helpers, target, readers, names := params ++ sizes } returnsWord .braced
  let ⟨work,bySteps⟩ ← Budget.steps fn readers params body policy
  let ⟨output,byWidth⟩ ← Budget.width fn readers params body width
  return ⟨fn,target,readers,params,returnsWord,body,work,output,bySteps,byWidth⟩

/-- Enter just after the declaration keyword. Leave all following tokens intact. -/
def parse (helpers : List Helper) (tokens : List String) : Except String (Func × List String) :=
  (parseFunc helpers).run tokens

end Lorenz.Stream
