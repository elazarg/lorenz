import Lorenz.Plugin.Entry
import Lorenz.Loan.Adapter
import Lorenz.Stream.Accept
import Lorenz.Project
import Lorenz.Replace

/-!
# A host entry for a checked stream

The stream determines the reader and word parameters. An optional
client budget fixes the admission threshold even across a cheaper
provider. It can only increase the allowance relative to that provider.
-/
namespace Lorenz.Plugin
open Scalar.Parse

/-- Client names denote positions. They remain bound to the same arguments
when the provider renames its formal readers. -/
private def aliases (f : Stream.Func) : Parser (List String) := do
  unless ← accept "(" do return []
  let mut names := []
  for _ in f.readers do
    if !names.isEmpty then expect ","
    let key ← name
    if names.contains key then throw s!"duplicate plugin reader '{key}'"
    names := key :: names
  expect ")"
  return names.reverse

open Stream.Budget (Ceiling)

private def diagonal : Ceiling → Loan.Bound
  | .common b => b
  | .readers p => Stream.Rates.uniform p

/-- Carry the provider's evidence up to the client's larger reservation.
Comparing the uniform ceilings alone would lose the input order. -/
private def pin {b work arity bill} (key metric : String) (names : List String)
    (provider : Option (Stream.RateQuote b work arity bill)) :
    (target : Ceiling) → Except String (Option (Stream.RateQuote b work arity (diagonal target)))
  | .common _ => .ok none
  | .readers p => do
    let some q := provider
      | throw s!"'{key}' needs a published {metric} price in reader lengths"
    if scope : Stream.Rates.scoped arity p = true then
      if fits : Stream.Rates.fits q.rates p = true then
        return some (q.weaken p scope fits)
      let showPrice := Stream.Rates.render names
      throw s!"cannot prove '{key}' {metric} estimate {showPrice q.rates} ≤ {showPrice p}"
    throw "reader index outside plugin signature"

private def contract (f : Stream.Func) (names : List String) : Parser Stream.Func := do
  unless ← accept "budget" do return f
  expect "steps"
  let u ← Stream.Budget.ceiling names
  expect "width"
  let v ← Stream.Budget.ceiling names
  let bySteps ← pin f.name "pass step" names f.bySteps u
  let byWidth ← pin f.name "width" names f.byWidth v
  if work : f.work.bill.fits (diagonal u) = true then
    if room : f.output.bill.fits (diagonal v) = true then
      return { f with
        work := f.work.publish (diagonal u) work
        output := f.output.publish (diagonal v) room
        bySteps, byWidth }
    else throw s!"cannot prove '{f.name}' width estimate {f.output.bill} ≤ {diagonal v}"
  else throw s!"cannot prove '{f.name}' pass step estimate {f.work.bill} ≤ {diagonal u}"

namespace Syntax

def header (lib : Modules.Library) : Parser (Stream.Func × List String) := do
  let key ← name
  if let some f := lib.streams.find? (·.name == key) then
    return (f, ← aliases f)
  let some loan := lib.loans.find? (·.name == key)
    | throw s!"unknown stream or loan '{key}'"
  let p ← Loan.Pass.check loan
  return (p.provider, ← aliases p.provider)

/-- Resolve the one public binding and preserve the predicate's value and work. -/
private def bindResult (hasWord : Bool) (e : Scalar.Expr) :
    Option {p : Scalar.Expr // ∀ env, p.run env =
      e.run (fun x => if hasWord && x == "result" then env "$result" else 0)} :=
  match e with
  | .lit w => some ⟨.lit w, fun _ => rfl⟩
  | .var x =>
    if h : hasWord && x == "result" then
      some ⟨.var "$result", fun _ => by simp only [Scalar.Expr.run, h, ite_true]⟩
    else none
  | .unary op x => do
    let ⟨a,ha⟩ ← bindResult hasWord x
    return ⟨.unary op a, fun env => by simp only [Scalar.Expr.run,ha]⟩
  | .bin op x y => do
    let ⟨a,ha⟩ ← bindResult hasWord x
    let ⟨b,hb⟩ ← bindResult hasWord y
    return ⟨.bin op a b, fun env => by simp only [Scalar.Expr.run,ha,hb]⟩
  | .select t x y => do
    let ⟨c,hc⟩ ← bindResult hasWord t
    let ⟨a,ha⟩ ← bindResult hasWord x
    let ⟨b,hb⟩ ← bindResult hasWord y
    return ⟨.select c a b, fun env => by simp only [Scalar.Expr.run,hc,ha,hb]⟩
  | .call .. => none

/-- A client may decide whether to pass on the emitted words. The
predicate sees the public return word only, even when provider locals
have the same names as client bindings. A failed record shape check
stays invalid even if a client would accept a zero result. -/
def applyPredicate (f : Stream.Func) (e : Scalar.Expr) :
    Option {g : Stream.Func // ∀ rs args, g.run rs args =
      let r := f.run rs args
      let valid := f.rows.inputs.isEmpty ||
        (Stream.Rows.shape f.readers f.rows.inputs).eval (f.pass rs args).1.env != 0
      (r.1, if valid then e.eval (fun x => if f.returnsWord && x == "result" then r.2 else 0)
            else 0)} := do
  if closed : f.body.exits = false then
    let ⟨p,ok⟩ ← bindResult f.returnsWord e
    let test := if f.rows.inputs.isEmpty then p else
      .select (Stream.Rows.shape f.readers f.rows.inputs) p (.lit 0)
    return ⟨f.accept test, fun rs args => by
      rw [f.run_accept test rs args closed]
      simp only [test,Scalar.Expr.eval,Stream.Func.run]
      split <;> rename_i h
      · simp only [h,Bool.true_or,ite_true,ok]
      · simp only [Scalar.Expr.run,ok,Bool.eq_false_iff.mpr h,Bool.false_or]⟩
  else none

/-- Add the predicate after applying any provider budget. Without
`accept`, keep the original validity convention and its price. -/
private def predicate (f : Stream.Func) : Parser Stream.Func := do
  unless ← accept "accept" do return f
  if ["", "publish", "then"].contains ((← get).headD "") then
    throw s!"expected a word expression after 'accept' for '{f.name}'"
  let names := if f.returnsWord then ["result"] else []
  let scope := if f.returnsWord then "only 'result' is in scope" else "no word result"
  let e ← EStateM.adaptExcept (fun msg => s!"{msg} in 'accept' for '{f.name}' ({scope})")
    (expression [] names)
  match (← get).head? with
  | some "accept" => throw s!"duplicate 'accept' for '{f.name}'"
  | some "budget" => throw "put 'accept' after the stage budget"
  | _ => pure ()
  let some g := applyPredicate f e | throw s!"invalid 'accept' for '{f.name}' ({scope})"
  return g.val

/-- A client can ask for a second width proof on any stage.
Word positions are local to the producer, independent of its chosen
formal names. The ordinary width still bounds the physical layout. -/
private def narrow (f : Stream.Func) :
    Parser (Option {i : Nat // Stream.Width.ByWord.check f.readers f.params f.body i}) := do
  unless ← accept "width" do return none
  expect "<="
  expect "arg"
  expect "("
  let some i := decimal? (← pop) | throw "expected the position of a word argument"
  expect ")"
  unless i < f.params.length do
    throw s!"'{f.name}' has no word argument at position {i}"
  if h : Stream.Width.ByWord.check f.readers f.params f.body i then
    return some ⟨i,h⟩
  throw s!"cannot prove '{f.name}' scratch width <= arg({i}) for every input"

def stageLimit := 64

private def arityError (n : Nat) := s!"expected {n} reader capacities after 'upto'"

/-- Recover names only on a malformed tuple, before the later headers
have been parsed. Use the same header parser for aliases and omit each
private handoff. Never use this lookahead to validate a program. -/
private def capacityError (lib : Modules.Library) (readers : List String)
    (index : Option Nat := none) : Parser α := do
  let mut rest ← get
  let mut names := readers.reverse
  for _ in [:stageLimit - 1] do
    let _ :: tail := rest.dropWhile (· != "then") | break
    let .ok ((f,labels),after) := (header lib).run tail | break
    let external := (if labels.isEmpty then f.readers else labels).tail
    names := external.reverse ++ names
    rest := after
  if let some reader := index.bind (names.reverse[·]?) then
    throw s!"expected a 32-bit input word count for reader '{reader}'"
  throw (arityError names.length)

/-- A tuple includes the external readers of later stages. Check its
arity once all headers have been read. An empty list always denotes
a scalar limit, so an explicit tuple must contain at least one word. -/
private def capacities (lib : Modules.Library) (readers : List String) : Parser (Nat × List Nat) := do
  unless ← accept "(" do
    let some bound := Scalar.word? (← pop) | throw "expected a 32-bit input word count"
    return (bound.toNat, [])
  let mut caps := []
  for _ in (← get) do
    if (← get).head? == some ")" then return ← capacityError lib readers
    let some bound := Scalar.word? (← pop)
      | return ← capacityError lib readers (some caps.length)
    caps := bound.toNat :: caps
    if ← accept ")" then return (span caps, caps.reverse)
    unless ← accept "," do return ← capacityError lib readers
  capacityError lib readers

def checkArity (caps : List Nat) (readers : Nat) : Parser Unit := do
  unless caps.isEmpty || caps.length == readers do throw (arityError readers)

/-- The stage's limit comes from the client, independently of its prices. -/
def stage (f : Stream.Func) (readers : List String) (limit : Nat) (caps : List Nat := []) :
    Parser {e : Entry // e.limit = limit} := do
  let provider ← predicate (← contract f readers)
  if positive : 0 < provider.readers.length then
    if flag : provider.returnsWord = true then
      return ⟨{provider,limit,positive,returns := flag,handoff := ← narrow provider,caps},rfl⟩
    else throw s!"'{f.name}' must return a validity word or use 'accept 1'"
  else throw s!"'{f.name}' must have at least one input array"

private def source (lib : Modules.Library) (next : Entry → Parser α)
    (afterPublish : α → Parser β) : Parser β := do
  expect "plugin"
  let (f,readers) ← header lib
  expect "upto"
  let (limit,caps) ← capacities lib (if readers.isEmpty then f.readers else readers)
  let first ← stage f readers limit caps
  let client ← next first.val
  expect "publish"
  let service ← afterPublish client
  expect "with"
  expect "quota"
  let token ← Named.quotaLabel
  unless token == "Calls" do throw "publish consumes quota(Calls)"
  expect ";"
  return service

/-- A terminal extension can change delivery without changing the
grammar of stream signatures, budgets, capacities or predicates. -/
def readWith (root : Modules.Project) (next : Entry → Parser α)
    (afterPublish : α → Parser β) : Except String β := do
  let (e,rest) ← (source root.lib next afterPublish).run root.tail root.site.report
  unless rest.isEmpty do throw (root.site.report rest "unexpected tokens after plugin entry")
  return e

def read (root : Modules.Project) (next : Entry → Parser α) : Except String α :=
  readWith root next pure

end Syntax

def parse (root : Modules.Project) : Except String Entry :=
  Syntax.read root fun e => do
    if (← get).head? == some "then" then throw "expected a single stream plugin, found a chain"
    if e.wordIndex.isSome then throw "use Pipeline for an argument-dependent width"
    Syntax.checkArity e.caps e.provider.readers.length
    return e

/-- Check the entry itself after rebuilding its import graph. The
second test covers the effective client prices as well as the stream
signature. The library check still applies to all exports. -/
def Entry.covers (a b : Entry) : Bool :=
  decide (b.limit ≤ a.limit ∧ a.caps = b.caps) &&
    Modules.Replacement.streamFits a.provider b.provider

theorem Entry.covers_sound {a b : Entry} (h : a.covers b = true) :
    a.provider.readers.length = b.provider.readers.length ∧
    a.provider.params.length = b.provider.params.length ∧
    ∀ ns budget, b.admitted ns budget = true → a.admitted ns budget = true := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨sig,_⟩ := Modules.Replacement.streamFits_sound h.2
  have le := Modules.Replacement.streamFitsAt_sound h.2
  exact ⟨congrArg Modules.Replacement.Signature.readers sig,
    congrArg Modules.Replacement.Signature.words sig, fun _ budget =>
    a.admitted_of_replacement budget b h.1.1 h.1.2 le⟩

theorem Entry.same_gates {a b : Entry} (ab : a.covers b = true) (ba : b.covers a = true)
    (ns : List Nat) (budget : Budget) : a.admitted ns budget = b.admitted ns budget :=
  Bool.eq_iff_iff.mpr ⟨(covers_sound ba).2.2 ns budget, (covers_sound ab).2.2 ns budget⟩

end Lorenz.Plugin
