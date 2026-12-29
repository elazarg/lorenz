import Lorenz.Measure
import Lorenz.TraceLaws

/-! Type-directed products and choices over the named linear context.
Every operation composes the existing structural rules with a permutation
of the live context. No owners are copied or forgotten. -/
namespace Lorenz.Named
open Static Store

structure Shift (xs : Fields) where
  ys : Fields
  code : Code (layout xs) (layout ys)

structure Choice (xs : Fields) where
  left : Fields
  right : Fields
  split : Code (layout xs) (.sum (layout left) (layout right))

def Choice.handle (c : Choice xs) (left : Code (layout c.left) k)
    (right : Code (layout c.right) k) : Code (layout xs) k :=
  .seq c.split (.branch left right)

/-- Attach the request and unpack its successful payload before the
continuations are checked. Budget the analysis for both alternatives
that split can return before the left arm is unpacked. -/
def Choice.prepare (p : Shift xs) (c : Choice p.ys) (left : Shift c.left) : Choice xs :=
  let test := p.code.seq (c.handle (left.code.seq .inl) .inr)
  ⟨left.ys, c.right, { test with flowWeight := 2 * test.flowWeight }⟩

/-- Handle a first-class choice at its creation site. -/
def Choice.after (p : Shift xs) (c : Choice p.ys) : Choice xs :=
  ⟨c.left, c.right, .seq p.code c.split⟩

theorem Choice.after_trace (p : Shift xs) (c : Choice p.ys)
    (left : Code (layout c.left) k) (right : Code (layout c.right) k) (env : Providers) :
    (((Choice.after p c).handle left right).link env).admittedTrace sem observe =
    ((p.code.seq (c.handle left right)).link env).admittedTrace sem observe :=
  Prog.admittedTrace_assoc Store.valid (p.code.link env) (c.split.link env)
    (.branch (left.link env) (right.link env))

/-- Every continuation sees the same payload, charge and event history
as in the separate commands. The equality includes all future bindings
and all budgets. Both sides return none on denied admission. -/
theorem Choice.prepare_trace (p : Shift xs) (c : Choice p.ys) (u : Shift c.left)
    (left : Code (layout u.ys) k) (right : Code (layout c.right) k) (env : Providers) :
    (((Choice.prepare p c u).handle left right).link env).admittedTrace sem observe =
    ((p.code.seq (c.handle (u.code.seq left) right)).link env).admittedTrace sem observe :=
  Prog.admittedTrace_conditional Store.valid (p.code.link env) (c.split.link env)
    (u.code.link env) (left.link env) (right.link env)

/-- Only stable owner types can be carried through a product or variant. -/
private def ownerType : Kind → Bool
  | .buffer | .saved | .pending | .unit | .quota _ => true
  | .pair a b | .sum a b => ownerType a && ownerType b
  | .sealed _ _ => true
  | .word | .writer => false

/-- Remove the two owners in order, then pair them in front of the remainder. -/
def pack (xs : Fields) (a b dest : String) : Except String (Shift xs) := do
  if a == b then throw "pack requires two distinct owners"
  let some ka := xs.lookup a | throw s!"unknown or consumed owner '{a}'"
  let p ← pick a ka xs
  let some kb := p.rest.lookup b | throw s!"unknown or consumed owner '{b}'"
  unless ownerType ka && ownerType kb do throw "pack requires owners, save raw words first"
  let q ← pick b kb p.rest
  if let .error msg := fresh q.rest dest then throw msg
  return ⟨(dest,.pair ka kb) :: q.rest,
    .seq p.take (.seq (.second q.take) (unassoc ka kb (layout q.rest)))⟩

def unpack (xs : Fields) (src a b : String) : Except String (Shift xs) := do
  let some (.pair ka kb) := xs.lookup src | throw s!"'{src}' is not a pair"
  let p ← pick src (.pair ka kb) xs
  if let .error msg := fresh p.rest a then throw msg
  if let .error msg := fresh ((a,ka) :: p.rest) b then throw msg
  return ⟨(a,ka) :: (b,kb) :: p.rest, .seq p.take .assoc⟩

def inject (xs : Fields) (key : String) (other : Kind) (left : Bool) :
    Except String (Shift xs) := do
  let some k := xs.lookup key | throw s!"unknown or consumed owner '{key}'"
  unless ownerType k && ownerType other do throw "sum requires owners, save raw words first"
  let p ← pick key k xs
  if left then
    return ⟨(key,.sum k other) :: p.rest, .seq p.take (.first .inl)⟩
  else
    return ⟨(key,.sum other k) :: p.rest, .seq p.take (.first .inr)⟩

/-- Each arm receives the same surviving context and its own payload type. -/
def casesOf (xs : Fields) (key : String) : Except String (Choice xs) := do
  let some (.sum l r) := xs.lookup key | throw s!"'{key}' is not a sum"
  let p ← pick key (.sum l r) xs
  return ⟨(key,l) :: p.rest, (key,r) :: p.rest, .seq p.take .dist⟩

def issue (xs : Fields) (key : String) (n : Nat) : Except String (Shift xs) := do
  let p ← pick key .buffer xs
  return ⟨(key,.sum .pending .buffer) :: p.rest, .seq p.take (.first (.prim (.reserve n)))⟩

open Scalar.Parse

def rewrap (ts : Types) (xs : Fields) (key : String) (target : Option String) :
    Except String (Shift xs) := do
  if let some tag := target then
    unless ts.owned.contains tag do throw s!"cannot seal private representation of '{tag}'"
    let some k := ts.entries.lookup tag | throw s!"unknown type '{tag}'"
    let p ← pick key k xs
    return ⟨(key,.sealed tag k) :: p.rest, p.take⟩
  let some (.sealed tag k) := xs.lookup key | throw s!"'{key}' is not sealed"
  unless ts.owned.contains tag do throw s!"cannot open private representation of '{tag}'"
  let p ← pick key (.sealed tag k) xs
  return ⟨(key,k) :: p.rest, p.take⟩

def quotaLabel : Parser String := do
  expect "("
  let tag ← name
  expect ")"
  return tag

private def parseKind (types : Fields) : Nat → Parser Kind
  | 0 => throw "owner type nested too deeply"
  | depth+1 => do
    match ← pop with
    | "array" => return .buffer
    | "saved" => return .saved
    | "pending" => return .pending
    | "unit" => return .unit
    | "(" =>
      let a ← parseKind types depth
      let delim ← pop
      unless delim == "," || delim == "|" do throw "expected ',' or '|' in owner type"
      let b ← parseKind types depth
      expect ")"
      return if delim == "," then .pair a b else .sum a b
    | t =>
      if t == "quota" && (← get).head? == some "(" then
        return .quota (← quotaLabel)
      let some repr := types.lookup t | throw s!"unknown owner type '{t}'"
      return .sealed t repr

/-- Only public types can be named in source. The internal writer never escapes. -/
def kind (ts : Types) : Parser Kind := parseKind ts.entries 32

private def nodes : Kind → Nat
  | .sealed _ k => 1 + nodes k
  | .pair a b | .sum a b => 1 + nodes a + nodes b
  | _ => 1

private def protocol (tag : String) : Parser (Option Resumption) := do
  unless ← accept "resume" do
    if ← accept "cancel" then throw s!"'{tag}' needs 'resume' before 'cancel'"
    return none
  let resume ← name
  unless ← accept "cancel" do throw s!"missing 'cancel' method for resumable owner '{tag}'"
  let cancel ← name
  if resume == cancel then throw s!"'{tag}' requires distinct resume and cancel procedures"
  return some ⟨resume, cancel⟩

def types (imported : Fields) (published : List (String × Measures) := [])
    (resumptions : List (String × Resumption) := []) : Parser Types := do
  let mut ts : Types := { entries := imported, published, resumptions }
  for _ in [:129] do
    unless ← accept "linear" do return ts
    let tag ← name
    if ["array", "word", "saved", "unit", "pending"].contains tag || (ts.entries.lookup tag).isSome then
      throw s!"duplicate owner type '{tag}'"
    expect "="
    let k ← kind ts
    if nodes k > 512 then throw "owner representation exceeds 512 nodes"
    let measures ← measureFields ts k
    let methods ← protocol tag
    expect ";"
    let next := match methods with
      | none => ts.resumptions
      | some r => (tag,r) :: ts.resumptions
    ts := ⟨(tag,k) :: ts.entries, tag :: ts.owned, (tag,measures) :: ts.published, next⟩
  throw "more than 128 owner declarations"

/-- All externally usable nominal types must have an unambiguous origin.
Types hidden inside a private representation stay private. -/
def visible (keys : List String) : Kind → Bool
  | .sealed tag _ => keys.contains tag
  | .pair a b | .sum a b => visible keys a && visible keys b
  | _ => true

end Lorenz.Named
