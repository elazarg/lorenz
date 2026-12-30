import Lorenz.Fact
import Lorenz.Scope
import Lorenz.ScalarParse

/-! Resolve public observations once, in the defining module. The checker
sees paths through the typed layout. Source clients see only published labels,
even when a label selects a resource inside a private component. -/
namespace Lorenz.Named
open Static Scalar.Parse

/-- A sequence and its length share a path but expose different facts.
The projection kind is part of an opaque owner's public interface. -/
inductive Observation where
  | measure
  | sequence
  deriving Repr, DecidableEq

def Observation.keyword : Observation → String
  | .measure => "measure"
  | .sequence => "sequence"

abbrev Measures := List (String × Fact.Path × Observation)

/-- The names of the two operations available to the next holder. -/
structure Resumption where
  resume : String
  cancel : String
  deriving DecidableEq, Repr

/-- Ownership of a representation stays local. Its named observations may
cross a module boundary together with the nominal type. -/
structure Types where
  entries : Fields := []
  owned : List String := []
  published : List (String × Measures) := []
  resumptions : List (String × Resumption) := []

def Types.measures (ts : Types) (tag : String) : Measures :=
  (ts.published.lookup tag).getD []

def Types.resumption (ts : Types) (tag : String) : Option Resumption :=
  ts.resumptions.lookup tag

def Types.describe (ts : Types) (tag : String) : String :=
  let fields := (ts.measures tag).map fun (key,_,obs) => s!" {obs.keyword} {key}"
  let header := "linear " ++ tag ++ String.join fields
  match ts.resumption tag with
  | none => header
  | some r => s!"{header} resume {r.resume} cancel {r.cancel}"

/-- Keep every public observation and pair of operations. The procedure
comparison separately checks the methods' contracts. -/
def Types.covers (new old : Types) : Bool :=
  (old.resumptions.all fun (tag,r) => new.resumption tag == some r) &&
  old.entries.all fun (tag,k) =>
    new.entries.lookup tag == some k && (old.measures tag).all fun (key,p) =>
      (new.measures tag).lookup key == some p

def Types.select (ts : Types) (keys : List String) : Types :=
  { entries := ts.entries.filter (keys.contains ·.1)
    owned := ts.owned.filter keys.contains
    published := ts.published.filter (keys.contains ·.1)
    resumptions := ts.resumptions.filter (keys.contains ·.1) }

private structure Projection where
  path : Fact.Path
  text : String
  isTag : Bool := false
  observation : Observation := .measure

/-- A sum can only be inspected in a result. Reaching a sealed owner ends
structural navigation. A named measure already has a complete resolved path. -/
private def project (ts : Types) (k : Kind) (result : Bool) : Parser Projection := do
  let mut ty := k
  let mut dirs : Fact.Path := []
  let mut labels := []
  for _ in [:64] do
    let key ← name
    labels := key :: labels
    match ty with
    | .pair a b =>
      match key with
      | "first" => ty := a; dirs := .fst :: dirs
      | "second" => ty := b; dirs := .snd :: dirs
      | _ => throw s!"expected 'first' or 'second' on a product, found '{key}'"
      expect "."
    | .sum a b =>
      unless result do throw "sum selectors are allowed only on procedure results"
      match key with
      | "left" => ty := a; dirs := .inl :: dirs
      | "right" => ty := b; dirs := .inr :: dirs
      | _ => throw s!"expected 'left' or 'right' on a sum, found '{key}'"
      unless ← accept "." do
        return ⟨dirs.reverse, String.intercalate "." labels.reverse, true, .measure⟩
    | _ =>
      let (suffix,obs) : Fact.Path × Observation ← match ty with
        | .sealed tag _ => do
          let some p := (ts.measures tag).lookup key
            | throw s!"'{tag}' has no public measure '{key}'"
          pure p
        | .buffer => match key with
          | "spare" => pure ([.fst], .measure)
          | "length" => pure ([.snd], .measure)
          | "contents" => pure ([.snd], .sequence)
          | _ => throw s!"expected 'spare', 'length' or 'contents' on an array, found '{key}'"
        | .quota _ =>
          unless key == "balance" do throw s!"expected 'balance' on a quota, found '{key}'"
          pure ([], .measure)
        | .pending => match key with
          | "width" => pure ([.fst], .measure)
          -- Before commit, spare capacity includes the reserved suffix.
          | "spare" => pure ([.snd, .fst], .measure)
          -- The initialized prefix excludes the reserved suffix.
          | "length" => pure ([.snd, .snd], .measure)
          | "contents" => pure ([.snd, .snd], .sequence)
          | _ => throw s!"expected 'width', 'spare', 'length' or 'contents' on a pending reservation, found '{key}'"
        | _ => throw s!"no resource measure '{key}' on this type"
      if ← accept "." then throw s!"cannot project through measure '{key}'"
      return ⟨dirs.reverse ++ suffix, String.intercalate "." labels.reverse, false, obs⟩
  throw "resource projection exceeds 64 components"

def measureFields (ts : Types) (k : Kind) : Parser Measures := do
  let mut resolved : Measures := []
  for _ in [:65] do
    let obs : Observation ← if ← accept "measure" then pure .measure
      else if ← accept "sequence" then pure .sequence
      else return resolved.reverse
    let key ← name
    if ["first","second","left","right","spare","width","measure","ensures"].contains key then
      throw s!"reserved measure name '{key}'"
    if (resolved.lookup key).isSome then throw s!"duplicate measure '{key}'"
    expect "="
    let p ← project ts k false
    unless p.observation == obs do
      throw s!"'{p.text}' is a {p.observation.keyword}, expected a {obs.keyword}"
    resolved := (key,p.path,obs) :: resolved
  throw "more than 64 public measures"

/-- The context layout is a right-nested product ending in unit. -/
private def field (xs : Fields) (key role : String) : Parser (Kind × Fact.Path) := do
  let mut dirs := []
  for (other,ty) in xs do
    if key == other then return (ty, dirs ++ [.fst])
    dirs := Fact.Dir.snd :: dirs
  throw s!"unknown procedure {role} '{key}'"

private def inputObservation (ts : Types) (params : Fields) (key : String) (allowWord : Bool)
    (want : Observation := .measure) :
    Parser (Fact.Path × String) := do
  let (k,base) ← field params key "input"
  if k == .word then
    if want == .sequence then throw s!"expected an input sequence, found word '{key}'"
    unless allowWord do throw "a guard requires an input owner measure"
    if ← accept "." then throw s!"word input '{key}' has no resource measures"
    return (base, key)
  expect "."
  let p ← project ts k false
  unless p.observation == want do
    throw s!"'{key}.{p.text}' is a {p.observation.keyword}, expected a {want.keyword}"
  return (base ++ p.path, key ++ "." ++ p.text)

private def offset (op : String) : Parser Nat := do
  let raw ← pop
  let some n := Scalar.word? raw | throw s!"expected a word literal after '{op}', found '{raw}'"
  return n.toNat

/-- Mirror Term.text. Subtraction saturates before the optional credit. -/
private def boundTerm (ts : Types) (params : Fields) : Parser (Fact.Term × String) := do
  let key ← pop
  unless Scalar.isName key do
    let some n := Scalar.word? key | throw s!"expected a word literal or input measure, found '{key}'"
    return (.lit n.toNat, "")
  let (path,label) ← inputObservation ts params key true
  let op :: rest ← get | return (.ref path, label)
  unless op == "+" || op == "-" do return (.ref path, label)
  set rest
  let n ← offset op
  if op == "+" then return (.ref path 0 n, label)
  let credit ← if ← accept "+" then offset "+" else pure 0
  return (.ref path n credit, label)

private def comparison : Parser (Option Fact.Direction) := do
  if ← accept ">=" then return some .lower
  if ← accept "<=" then return some .upper
  return none

private def exitGuards (ts : Types) (params : Fields) : Parser (List Fact.Guard) := do
  unless ← accept "when" do return []
  let mut guards := []
  for _ in [:64] do
    let (path,label) ← inputObservation ts params (← name) false
    let some dir ← comparison | throw s!"expected '>=' or '<=' after '{label}'"
    let value ← pop
    let some n := Scalar.word? value | throw s!"expected a guard threshold literal, found '{value}'"
    guards := ⟨path,n.toNat,label,dir⟩ :: guards
    unless ← accept "&&" do return guards.reverse
  throw "more than 64 conditions in an exit guard"

/-- A suffix refers only to word arguments and constants. Normalize
literal spellings so that 0xff and 255 have the same public form. -/
private def suffix (params : Fields) : Parser (List Fact.Term × String) := do
  expect "["
  if ← accept "]" then return ([],"")
  let mut terms := []
  let mut labels := []
  for _ in [:Fact.Sequence.limit] do
    let key ← pop
    if let some n := Scalar.word? key then
      terms := Fact.Term.lit n.toNat :: terms
      labels := toString n.toNat :: labels
    else
      unless Scalar.isName key do throw s!"expected a word literal or word input, found '{key}'"
      let (k,path) ← field params key "input"
      unless k == .word do throw s!"expected a word input in a sequence suffix, found '{key}'"
      terms := Fact.Term.ref path :: terms
      labels := key :: labels
    if ← accept "]" then
      return (terms.reverse, " ++ [" ++ String.intercalate "," labels.reverse ++ "]")
    expect ","
  throw s!"more than {Fact.Sequence.limit} words in a sequence suffix"

/-- One or more input sequences in order, then at most one word suffix.
The input paths and the suffix have separate limits. -/
private def sequenceBound (ts : Types) (params : Fields) : Parser (Fact.Bound × String) := do
  let (src,input) ← inputObservation ts params (← name) false .sequence
  let mut more := []
  let mut labels := [input]
  for i in [:Fact.Sequence.limit] do
    unless ← accept "++" do break
    unless (← get).head?.any Scalar.isName do
      let (words,extra) ← suffix params
      if ← accept "++" then throw "a word suffix must come last in a sequence"
      return (.contents src words more.reverse, String.intercalate " ++ " labels.reverse ++ extra)
    if i + 1 == Fact.Sequence.limit then
      throw s!"more than {Fact.Sequence.limit} input sequences"
    let (path,label) ← inputObservation ts params (← name) false .sequence
    more := path :: more
    labels := label :: labels
  return (.contents src [] more.reverse, String.intercalate " ++ " labels.reverse)

/-- Exact amounts expand into two ordinary inequalities. They share the
same resolved result path and input expression. -/
private def clause (ts : Types) (params results : Fields) : Parser (List Fact.Clause) := do
  let negated ← accept "!"
  let key ← name
  let (k,base) ← field results key "result"
  expect "."
  let p ← project ts k true
  let label := key ++ "." ++ p.text
  let op ← comparison
  let eq ← accept "=="
  if p.isTag then
    if op.isSome || eq then throw s!"'{label}' is a tag, expected a resource measure"
    let bound : Fact.Bound := if negated then .exclude else .tag
    return [⟨base ++ p.path, bound, label, "", ← exitGuards ts params⟩]
  if negated then throw "only an exit tag can be excluded with '!'"
  if p.observation == .sequence then
    unless eq && op.isNone do throw s!"expected '==' and an input sequence after '{label}'"
    let (bound,input) ← sequenceBound ts params
    let next := (← get).head?
    if next == some "+" || next == some "-" then throw "arithmetic is unavailable on sequences"
    if next == some "when" then throw "only an exit tag can have a 'when' guard"
    return [⟨base ++ p.path, bound, label, input, []⟩]
  unless op.isSome || eq do throw s!"expected '>=', '<=' or '==' after '{label}'"
  if op.isSome && eq then throw s!"multiple comparisons after '{label}'"
  let (term,input) ← boundTerm ts params
  if ← accept "when" then throw "only an exit tag can have a 'when' guard"
  let atPath := fun bound => Fact.Clause.mk (base ++ p.path) bound label input []
  match op with
  | some .lower => return [atPath (.lower term)]
  | some .upper => return [atPath (.upper term)]
  | none => return [atPath (.lower term), atPath (.upper term)]

/-- Additional promises about the amortized step debit, including the
call frame's dispatch tick. Only a result tag may select a price. -/
def debitClauses (ts : Types) (results : Fields) : Parser (List Debit) := do
  let mut ds : List Debit := []
  for _ in [:65] do
    unless ← accept "on" do return ds.reverse
    if ds.length == 64 then break
    let key ← name
    let (k,base) ← field results key "result"
    expect "."
    let p ← project ts k true
    let label := key ++ "." ++ p.text
    unless p.isTag do throw s!"expected an exit tag before debit, found '{label}'"
    expect "debit"
    expect "<="
    let limit ← amount
    if ds.any (·.label == label) then throw s!"duplicate debit for '{label}'"
    ds := ⟨base ++ p.path,label,limit⟩ :: ds
  throw "more than 64 exit debits"

/-- Numeric equalities use two slots. Sequence equalities use one. -/
def postconditions (ts : Types) (params results : Fields) : Parser (List Fact.Clause) := do
  let mut clauses := []
  for _ in [:65] do
    unless ← accept "ensures" do return clauses.reverse
    clauses := (← clause ts params results).reverse ++ clauses
    if clauses.length > 64 then break
  throw "more than 64 procedure postconditions"

end Lorenz.Named
