import Lorenz.Reclaim
import Lorenz.Bill
import Lorenz.Visit
import Lorenz.Pop
import Lorenz.StreamPrice
import Lorenz.Modules
import Lorenz.Quota
import Lorenz.QuotaFacts
import Lorenz.Post.Split
import Lorenz.NextTest

/-!
# Named programs

Elaboration consumes names even in untaken branches. Every result is a
typed block in the same executable language as the structural frontend.
-/
namespace Lorenz.Named
open Static Store
open Scalar.Parse (Parser accept expect pop name)

open Modules (Library)

structure Chunk (xs : Fields) where
  ys : Fields
  code : Code (layout xs) (layout ys)
  ops : Nat := 1
  growth : Nat := 0

def Chunk.to (p : Chunk xs) (ys : Fields) : Except String (Code (layout xs) (layout ys)) :=
  if h : p.ys = ys then .ok (h ▸ p.code)
  else do return .seq p.code (← permute p.ys ys)

def Chunk.compose (p : Chunk xs) (q : Chunk p.ys) : Chunk xs :=
  ⟨q.ys, (Block.seq p.code q.code.atExit).atExit, p.ops + q.ops, p.growth + q.growth⟩

abbrev Tokens := List String
structure Body where
  tokens : Tokens
  following : Nat

abbrev Build := (xs : Fields) → Body → Except String (Chunk xs)

private def up {α : Type} (r : Except String α) : Except String (ULift.{1} α) :=
  match r with
  | .ok x => .ok ⟨x⟩
  | .error e => .error e

def expr (lib : Library) (xs : Fields) : Parser Scalar.Expr := do
  let (e, rest) ← liftM (Scalar.parseExpr lib.words (names xs) (← get))
  set rest
  return e

def number (maxValue : Nat) : Parser Nat := do
  let text ← pop
  let some n := Scalar.word? text | throw s!"expected an unsigned 32-bit literal, found '{text}'"
  if n.toNat > maxValue then throw s!"limit exceeds {maxValue}"
  return n.toNat

/-- When the last owner leaves, expose the unit result of the release.
The next allocation then starts with a known logical size of zero. -/
private def removePicked {xs : Fields} {k : Kind} (p : Pick xs k) (close : Code k .unit) :
    Chunk xs :=
  match p with
  | ⟨[], take, _⟩ => ⟨[], .seq take (.seq .ununit close), 1, 0⟩
  | ⟨rest, take, _⟩ => ⟨rest, .seq take (.seq (.first close) (.seq .swap .ununit)), 1, 0⟩

def remove (xs : Fields) (key : String) : Except String (Chunk xs) := do
  if let some (.quota _) := xs.lookup key then
    throw s!"cannot drop quota '{key}', spend, merge or return it"
  if xs.lookup key == some Kind.saved then
    return removePicked (← pick key .saved xs) (.prim .release)
  return removePicked (← pick key .buffer xs) (.prim .drop)

def pushExpr (xs : Fields) (key : String) (e : Scalar.Expr) :
    Except String (Code (layout xs) (layout xs)) := do
  let p ← pick key .buffer xs
  return .seq (word xs e) (.seq (.second p.take) (.seq (group (layout p.rest) .buffer)
    (.seq (.first (.prim .pushWord)) p.put)))

theorem write_copies (p : Pending) (x : Word) :
    write p (fun _ => x) = p.finish x := by
  have same : (List.range p.width).map (fun _ => x) = List.replicate p.width x := by
    simpa only [List.length_range] using
      (List.map_eq_replicate_iff (l := List.range p.width) (f := fun _ => x) (b := x)).mpr
        (by intros; rfl)
  simp [write,Pending.finish,same]

/-- Filling with a computed word is still the ordinary indexed write.
The writer is constant, which proves a stronger sequence summary. -/
def fillWord : Code (.pair .pending .word) .buffer :=
  let copies := pureEdit (a := .word) (b := .writer) (fun x _ => x) (fun _ => rfl)
  let fill : Code (.pair .pending .word) .buffer := .seq (.second copies) (.prim .write)
  let filled := fill.withFlow (fun m => [Transfer.fill m.fst m.snd]) (by
    rintro ⟨(p : Pending),(x : Word)⟩ s root m h
    change Fact.Holds root m (.pair (pendingSize.view p) (.atom x.toNat)) at h
    refine ⟨_,List.mem_singleton_self _,?_⟩
    change Fact.Holds root _ (bufferSize.view (write p (fun _ => x)))
    rw [write_copies]
    exact Transfer.fill_ok h.fst h.snd)
  { filled with owner? := some ⟨.fill, by
    rintro ⟨(p : Pending),(x : Word)⟩ s
    change Owner.Plan.fill.eval (.pair (pendingSize.view p) (wordSize.view x)) s =
      some (bufferSize.view (write p (fun _ => x)),.zero)
    rw [write_copies]
    simp [Owner.Plan.eval, pendingSize, bufferSize, wordSize, Pending.finish, Buffer.spare, Nat.sub_sub]⟩ }

def closeTicket (key : String) (xs : Fields) (value : Option Scalar.Expr) :
    Except String (Chunk xs) := do
  let p ← pick key .pending xs
  let out := (key,Kind.buffer)::p.rest
  match value with
  | none => return ⟨out, .seq p.take (.first (.prim .cancel)), 1, 0⟩
  | some e =>
    return ⟨out, .seq (word xs e) (.seq (.second p.take) (.seq
      (group (layout p.rest) .pending) (.first fillWord))), 1, 0⟩

def deliver (xs : Fields) (dest : Option String) : Except String
    (Code (.pair .word (layout xs)) (layout xs)) := do
  match dest with
  | none => return eraseWord (layout xs)
  | some key => return .seq (.tick 1) (← updateWord xs key)

/-- Deferred pool commands keep the original token suffix for diagnostics.
A conditional following `else` is one command, including any later arms. -/
private def readBody (chain : Bool) : Parser Body := do
  unless chain do expect "{"
  let mut depth := 0
  let mut rev := []
  for _ in [:65536] do
    let tok ← pop
    if tok == "}" then
      if depth == 0 then
        if chain then throw "expected a block after else if"
        return ⟨rev.reverse,(← get).length+1⟩
      depth := depth - 1
      if chain && depth == 0 && (← get).head? != some "else" then
        return ⟨(tok :: rev).reverse,(← get).length⟩
    if tok == "{" then depth := depth + 1
    rev := tok :: rev
  throw "unclosed block"

private def block := readBody false

private def alternative : Parser Body := do
  readBody ((← get).head? == some "if")

private def otherwise : Parser Body := do
  if ← accept "else" then alternative else return ⟨[],0⟩

structure Procedure where
  key : String
  params : Fields
  results : Fields
  body : Chunk params
  checked : body.ys = results
  bill : Bill
  paid : bill.check body.code = true
  clauses : List Fact.Clause
  internal : body.code.internal = true
  certified : Fact.check (layout params) body.code.flow clauses = true

/-- Every accepted postcondition holds for the original arguments and
every free-cell allowance, including executions that refuse a request. -/
def Procedure.obeys (p : Procedure) (cs : List Fact.Clause) : Prop :=
  ∀ (x : Value p.params) s, Fact.Satisfies cs ((layout p.params).measure.view x)
    ((layout p.body.ys).measure.view ((Prog.call p.body.code.code).run sem x s).1)

theorem Procedure.obeys_declared (p : Procedure) : p.obeys p.clauses :=
  fun x s => Fact.check_sound p.certified x _ (p.body.code.describes x s)

def Procedure.signature (p : Procedure) : Signature :=
  ⟨p.key, p.params, p.body.ys, p.bill, p.clauses⟩

theorem Procedure.link_obeys (p : Procedure) (env : Providers) (x : Value p.params) (s : Nat) :
    Fact.Satisfies p.clauses ((layout p.params).measure.view x)
      ((layout p.body.ys).measure.view ((p.body.code.link env).run sem x s).1) :=
  Fact.check_sound p.certified x _ (p.body.code.linked_describes env x s)

def Procedure.implementation (p : Procedure) (env : Providers) : p.signature.Implementation where
  code := .call (p.body.code.link env)
  shaped := .call (p.body.code.shaped env)
  priced := Bill.dispatch _ env p.paid
  internal := (p.body.code.internal_ok env).trans p.internal
  facts := p.link_obeys env
  debited := Bill.debited _ env p.paid

/-- The body selected at a direct call, including the original fallback. -/
def Procedure.binding (p : Procedure) (env : Providers) : p.signature.Implementation :=
  match env.lookup p.signature with
  | some impl => impl
  | none => p.implementation env

private def Procedure.localPrice (p : Procedure) :
    LocalPrice (layout p.params).measure (layout p.body.ys).measure (fun e => (p.binding e).code) where
  cost mode n ms := match mode with
    | .linked => p.body.code.localPrice.call.cost .linked n ms
    | .portable => ⟨p.bill.demand n,p.bill.allowance.quote n (n + p.bill.growAt n),
      n + p.bill.growAt n,
      LocalPrice.advance (.single p.signature.publish) 1 ms⟩
  sound mode env a s n root ms size h := by
    cases mode
    · exact p.body.code.localPrice.call.sound .linked env a s n root ms size h
    let f := p.binding env
    obtain ⟨direct,growth⟩ := f.isolated n a s size
    have upper := Nat.add_le_add size (p.bill.allowance.grow_mono size)
    have amortized := (f.priced.paid a s (n + p.bill.growAt n) upper).2
    exact ⟨direct,amortized.weaken (p.bill.allowance.quote_mono size),
      Nat.le_trans growth (Nat.add_le_add size (Nat.le_refl _)),
      LocalPrice.advance_ok (w := 1) (Fact.Describes.single (f.publish_sound a s)) h⟩

/-- The public transfer includes the quota consequences of the signature.
A concrete quote may additionally use the selected code. A portable quote
covers every implementation at this call site. -/
def Procedure.invoke (p : Procedure) : Code (layout p.params) (layout p.body.ys) :=
  let call := Block.call p.body.code
  let choose := p.binding
  { call with
    allowed := fun _ => true
    allowed_ok := fun env => Prog.allowed_of_internal (choose env).internal
    flowWeight := 1
    summarize := Fact.Analysis.single p.signature.publish
    link := fun env => (choose env).code
    view := .invoke p.signature (fun env => (choose env).code)
    effects := .invoke (b := p.signature) choose
    releases := .provider p.signature.publish
      (fun env x s => (choose env).publish_sound x s)
      (fun env => (choose env).internal)
    calls := .single ⟨p.signature, fun env => (choose env).code, by
      intro env f yes
      simp [choose, binding, yes]⟩
    original := by
      change Prog.call (p.body.code.link .original) = Prog.call p.body.code.code
      rw [p.body.code.original]
    localPrice := p.localPrice.cut
    stepAnalysis := StepAnalysis.summary (u := p.bill.allowance)
      (fun e => (choose e).priced) p.signature.publish
      (fun e x s => (choose e).publish_sound x s)
      p.bill.debits (fun e => (choose e).debited)
    portable := p.bill.allowance
    shaped := fun env => (choose env).shaped
    priced := fun env => (choose env).priced
    covers := fun env n x s => Fact.Describes.single
      ((choose env).publish_sound x s) n }

inductive Method where
  | resume | cancel
  deriving DecidableEq

def Procedure.next (p : Procedure) {owner : Kind} (ok : p.signature.takes owner = true) :
    Next owner := ⟨p.signature, ok⟩

/-- Resolve only the published method and its proof of the input shape.
Both source dispatch and the size test use this same signature. -/
def nextContract (ts : Types) (ps : List Procedure) (owner : Kind) (method : Method) :
    Except String (Next owner) := do
  let .sealed tag _ := owner | throw s!"expected a resumable owner, found {typeName owner}"
  let some methods := ts.resumption tag | throw s!"'{tag}' has no resumption contract"
  let key := match method with
    | .resume => methods.resume
    | .cancel => methods.cancel
  let some f := ps.find? (·.key == key) | throw s!"procedure '{key}' is unavailable here"
  if h : f.signature.takes owner then return f.next h
  throw s!"procedure '{key}' cannot consume this handle"

private structure Actual where
  key : String
  args : Fields
  values : List (String × Scalar.Expr)
  out : Fields

private def adapt (a b : Kind) : Except String (Code a b) :=
  if h : a = b then .ok (by subst b; exact .skip)
  else .error "argument and parameter types differ"

private def applyProc (xs : Fields) (f : Procedure) (a : Actual) : Except String (Chunk xs) := do
  let mut staged : Chunk xs := ⟨xs, .skip, 0, 0⟩
  for (key,e) in a.values do
    let old := staged
    staged := ⟨(key,.word)::old.ys, .seq old.code (word old.ys e), old.ops+1, 0⟩
  let p ← separate staged.ys a.args
  let before ← adapt (layout a.args) (layout f.params)
  let after ← adapt (layout f.body.ys) (layout a.out)
  let ys := a.out ++ p.rest
  if (ys.map Prod.fst).eraseDups.length != ys.length then throw s!"'{a.key}' results overlap live owners"
  return ⟨ys, .seq staged.code (.seq p.separate (.seq
    (.first (.seq before (.seq f.invoke after))) (joinFields a.out p.rest))),
    1+staged.ops, 0⟩

private def parseActual (lib : Library) (xs : Fields) (f : Signature) : Parser Actual := do
  expect "("
  let mut args := []
  let mut values := []
  let mut rename : List (String × String) := []
  for (param,k) in f.params do
    if !args.isEmpty then expect ","
    if k == .word then
      let tmp := "$" ++ param
      args := (tmp,k) :: args
      values := (tmp, ← expr lib xs) :: values
    else
      let arg ← name
      args := (arg,k) :: args
      rename := (param,arg) :: rename
  expect ")"
  let explicit ← accept "as"
  if explicit then
    if let result :: ";" :: _ ← get then
      if f.results.length == 1 && Scalar.isName result then
        let msg := s!"expected '(', found '{result}'\nEven one result name needs parentheses."
        if (xs.lookup result).isSome && !rename.any (·.2 == result) then
          throw s!"{msg} '{result}' is still live. Choose a fresh result name."
        throw s!"{msg} Write 'as ({result});'."
    expect "("
  let mut outs := []
  for (result,k) in f.results do
    if explicit && !outs.isEmpty then expect ","
    let key ← if explicit then name else pure ((rename.lookup result).getD result)
    outs := (key,k) :: outs
  if explicit then expect ")"
  expect ";"
  return ⟨f.key, args.reverse, values.reverse, outs.reverse⟩

private inductive Cmd where
  | each (item reader : String) (n : Nat) (body : Body)
  | read (item reader : String) (atIndex : Option Scalar.Expr) (l r : Body)
  | invoke (a : Actual)
  | fits (method : Method) (key : String) (limits : Budget) (yes no : Body)
  | pack (a b dest : String)
  | unpack (src a b : String)
  | rewrap (key : String) (target : Option String)
  | inject (key : String) (other : Kind) (left : Bool)
  | issue (key : String) (width : Scalar.Expr) (limit : Nat)
  | cases (key : String) (l r : Body)
  | split (key : String) (amount : Scalar.Expr)
  | ifSplit (key : String) (amount : Scalar.Expr) (part : String) (l r : Body)
  | merge (part key : String)
  | spend (key : String)
  | array (key : String)
  | word (key : String) (e : Scalar.Expr)
  | set (key : String) (e : Scalar.Expr)
  | drop (key : String)
  | publish (key : String)
  | trim (key : String)
  | push (key : String) (e : Scalar.Expr)
  | close (key : String) (value : Option Scalar.Expr)
  | cond (test : Scalar.Expr) (yes no : Body)
  | loop (n : Nat) (body : Body)
  | reserve (key : String) (e : Scalar.Expr) (limit : Nat) (yes no : Body)
  | loan (f : Loan.Func) (key : String) (rs : List String) (args : Scalar.Args) (dest : Option String)
  | stream (f : Stream.Func) (key : String) (rs : List String) (args : Scalar.Args)
      (dest : Option String) (limit : Option Nat) (yes no : Body)

private def call (ps : List Procedure) (lib : Library) (xs : Fields) : Parser Cmd := do
  let fn ← name
  if let some f := ps.find? (·.key == fn) then return .invoke (← parseActual lib xs f.signature)
  let loanFn := lib.loans.find? (·.name == fn)
  let streamFn := lib.streams.find? (·.name == fn)
  let (arity,count,returnsWord) ← match loanFn, streamFn with
    | some f, _ => pure (f.readers.length, f.params.length, f.returnsWord)
    | _, some f => pure (f.readers.length, f.params.length, f.returnsWord)
    | _, _ => throw s!"unknown array function '{fn}'"
  expect "("
  let key ← name
  let mut readers := []
  for _ in [:arity] do
    expect ","
    let arg ← name
    if arg == key && !loanFn.any (·.readOnly) then throw s!"reader '{arg}' aliases the mutable target of '{fn}'"
    readers := arg :: readers
  let mut args := []
  for _ in [:count] do
    expect ","
    args := (← expr lib xs) :: args
  expect ")"
  let dest ← if ← accept "into" then pure (some (← name)) else pure none
  if !returnsWord && dest.isSome then throw s!"'{fn}' has no word result"
  let operands := Scalar.Args.ofList args.reverse
  if let some f := loanFn then
    expect ";"
    return .loan f key readers.reverse operands dest
  let some f := streamFn | throw "missing stream"
  let limit ← if ← accept "upto" then pure (some (← number 4096)) else pure none
  return .stream f key readers.reverse operands dest limit (← block) (← otherwise)

private def width (lib : Library) (xs : Fields) : Parser (Scalar.Expr × Nat) := do
  let e ← expr lib xs
  if ← accept "upto" then return (e, ← number 4096)
  let .lit n := e | throw "computed reservations need an 'upto' bound"
  if n.toNat > 4096 then throw "reservation exceeds 4096"
  return (e,n.toNat)

private def dispatch (ts : Types) (ps : List Procedure) (lib : Library) (xs : Fields)
    (method : Method) : Parser Cmd := do
  let "(" :: key :: _ ← get | throw "expected a handle in parentheses"
  let some k := xs.lookup key | throw s!"unknown or consumed owner '{key}'"
  let c ← liftM (nextContract ts ps k method)
  return .invoke (← parseActual lib xs c.signature)

private def fitTest (method : Method) : Parser Cmd := do
  let key ← name
  expect "steps"
  let steps ← Scalar.Parse.amount
  expect "cells"
  let cells ← Scalar.Parse.amount
  expect "frames"
  let frames ← Scalar.Parse.amount
  return .fits method key ⟨steps,cells,frames⟩ (← block) (← otherwise)

private def command (ts : Types) (ps : List Procedure) (lib : Library) (xs : Fields) : Parser Cmd := do
  let op ← pop
  match op with
  | "resume" => dispatch ts ps lib xs .resume
  | "cancel" =>
    if (← get).head? == some "(" then return ← dispatch ts ps lib xs .cancel
    let key ← name
    expect ";"
    return .close key none
  | "if" =>
    if let "fits" :: action :: rest ← get then
      if action == "resume" || action == "cancel" then
        set rest
        return ← fitTest (if action == "resume" then .resume else .cancel)
    if let "split" :: key :: rest ← get then
      if Scalar.isName key then
        set rest
        let n ← expr lib xs
        expect "as"
        let part ← name
        liftM (fresh xs part)
        let yes ← block
        expect "else"
        return .ifSplit key n part yes (← alternative)
    if ← accept "pop" then
      let item ← name
      liftM (fresh xs item)
      expect "="
      let key ← name
      return .read item key none (← block) (← otherwise)
    if ← accept "read" then
      let item ← name
      liftM (fresh xs item)
      expect "="
      let key ← name
      expect "["
      let offset ← expr lib xs
      expect "]"
      return .read item key (some offset) (← block) (← otherwise)
    return .cond (← expr lib xs) (← block) (← otherwise)
  | "for" =>
    let item ← name
    liftM (fresh xs item)
    expect "in"
    let key ← name
    expect "upto"
    return .each item key (← number 4096) (← block)
  | "repeat" => return .loop (← number 4096) (← block)
  | "call" => call ps lib xs
  | "match" =>
    let key ← name
    expect "{"
    expect "left"
    let l ← block
    expect "right"
    let r ← block
    expect "}"
    return .cases key l r
  | "reserve" =>
    let key ← name
    let (e,limit) ← width lib xs
    let yes ← block
    expect "else"
    return .reserve key e limit yes (← alternative)
  | _ =>
    let key ← name
    let cmd ← match op with
      | "split" => pure (.split key (← expr lib xs))
      | "merge" => do expect "into"; pure (.merge key (← name))
      | "spend" => pure (.spend key)
      | "pack" => do
        let second ← name
        expect "as"
        pure (Cmd.pack key second (← name))
      | "unpack" => do
        expect "as"
        pure (.unpack key (← name) (← name))
      | "seal" => do expect "as"; pure (.rewrap key (some (← name)))
      | "open" => pure (.rewrap key none)
      | "left" | "right" => pure (.inject key (← kind ts) (op == "left"))
      | "issue" => do
        let (e,n) ← width lib xs
        pure (.issue key e n)
      | "array" => do liftM (fresh xs key); pure (Cmd.array key)
      | "word" => do
        liftM (fresh xs key)
        expect "="
        pure (.word key (← expr lib xs))
      | "set" => do expect "="; pure (.set key (← expr lib xs))
      | "push" => pure (.push key (← expr lib xs))
      | "trim" => pure (.trim key)
      | "drop" => pure (.drop key)
      | "publish" => pure (.publish key)
      | "fill" => pure (.close key (some (← expr lib xs)))
      | _ => throw s!"unknown pool command '{op}'"
    expect ";"
    return cmd

/-- Branches can change the live owners. They must agree on the output
names and types, up to permutation, even when one arm is unreachable. -/
private def joinChoice (c : Choice xs) (left : Chunk c.left) (right : Chunk c.right)
    (growth : Nat := 0) : Except String (Chunk xs) := do
  let other ← right.to left.ys
  return ⟨left.ys, c.handle left.code other, left.ops+right.ops+1,
    growth + max left.growth right.growth⟩

private def choose (build : Build) (c : Choice xs) (l r : Body) (growth : Nat := 0) :
    Except String (Chunk xs) := do
  joinChoice c (← build c.left l) (← build c.right r) growth

private def branches (build : Build) (xs : Fields) (yes no : Body)
    (test : Code (layout xs) (.sum (layout xs) (layout xs))) (growth : Nat := 0) :
    Except String (Chunk xs) :=
  choose build ⟨xs, xs, test⟩ yes no growth

private def shifted (p : Shift xs) (n := 0) : Chunk xs := ⟨p.ys, p.code, 1, n⟩

/-- An open must be legal here and leave a pair that can actually be unpacked. -/
private def unpackHint (ts : Types) (xs : Fields) (key a b : String) : String := Id.run do
  let .ok opened := rewrap ts xs key none | return ""
  let .ok _ := unpack opened.ys key a b | return ""
  return s!"\n'{key}' is sealed. Insert 'open {key};' before 'unpack'."

private def step (ts : Types) (ps : List Procedure) (build : Build) (xs : Fields) (cmd : Cmd) : Except String (Chunk xs) := do
  match cmd with
  | .each item key n body =>
    let p ← pick key .buffer xs
    let locals := (item,Kind.word) :: p.rest
    let op ← build locals body
    let action ← op.to locals
    return ⟨xs, .seq p.take (.seq (visit (layout p.rest) n action) p.put),
      1 + max 1 n * (1 + op.ops), n * op.growth⟩
  | .read item key offset l r =>
    let probe : Code (layout xs) (.sum (.pair .word (layout xs)) (layout xs)) ←
      match offset with
      | some e => do
        let ⟨view⟩ ← up (reader key xs)
        pure (.seq (word xs e) (fetch xs view))
      | none => popFrom xs key
    let left ← build ((item,.word)::xs) l
    let ⟨ys,erase⟩ ← discard left.ys item
    let right ← build xs r
    let other ← right.to ys
    return ⟨ys, .seq probe (.branch (.seq left.code erase) other),
      left.ops+right.ops+1, max left.growth right.growth⟩
  | .invoke a =>
    let some f := ps.find? (·.key == a.key) | throw "unknown procedure"
    applyProc xs f a
  | .pack a b dest => return shifted (← pack xs a b dest)
  | .unpack src a b =>
    return shifted (← (unpack xs src a b).mapError fun msg => msg ++ unpackHint ts xs src a b)
  | .rewrap key target => return shifted (← rewrap ts xs key target)
  | .inject key other l => return shifted (← inject xs key other l)
  | .issue key e n =>
    if let .lit x := e then
      if x.toNat ≤ n then return shifted (← issue xs key x.toNat) x.toNat
    return shifted (← issueDynamic xs key e n) n
  | .cases key l r => choose build (← casesOf xs key) l r
  | .split key e => return shifted (← splitQuota xs key e)
  | .ifSplit key e part l r => choose build (← splitChoice xs key e part) l r
  | .merge part key => return shifted (← mergeQuota xs part key)
  | .spend key =>
    let ⟨tag⟩ ← quotaTag xs key
    return removePicked (← pick key (.quota tag) xs) (.prim (.spend tag))
  | .array key =>
    return ⟨(key,.buffer)::xs, .seq .unit (.seq .swap (.first (.prim .newBuffer))), 1, 0⟩
  | .word key e =>
    let ys := (key,Kind.saved)::xs
    let store ← updateWord ys key
    return ⟨ys, .seq (word xs e) (.seq (.second (.seq .unit
      (.seq .swap (.first (.prim (.save 0)))))) store), 1, 0⟩
  | .set key e =>
    let save ← updateWord xs key
    return ⟨xs, .seq (word xs e) (.seq (.tick 1) save), 1, 0⟩
  | .drop key => remove xs key
  | .publish key => return removePicked (← pick key .buffer xs) (.prim .publish)
  | .push key e => return ⟨xs, ← pushExpr xs key e, 1, 1⟩
  | .trim key =>
    let p ← pick key .buffer xs
    return ⟨xs, .seq p.take (.seq (.first (.prim .trim)) p.put), 1, 0⟩
  | .fits method key limits yes no =>
    let some k := xs.lookup key | throw s!"unknown or consumed owner '{key}'"
    let ⟨c⟩ ← up (nextContract ts ps k method)
    branches build xs yes no (← c.inspect limits xs key)
  | .cond test yes no =>
    branches build xs yes no (.seq (word xs test) (guardWord (layout xs)))
  | .loop n body =>
    let sub ← build xs body
    let iter ← sub.to xs
    return ⟨xs, Block.counted (t := layout xs) n (.seq (.tick 1) iter),
      1 + max 1 n * (1 + sub.ops), n * sub.growth⟩
  | .close key e => closeTicket key xs e
  | .reserve key e limit l r =>
    let c ← reserveChoice xs key e limit
    let ready ← build c.left l
    unless ready.ys.lookup key == some Kind.buffer do
      throw s!"reserve must restore '{key}' as an array (fill or cancel the pending write)"
    joinChoice c ready (← build c.right r) limit
  | .loan f key readers args dest =>
    let p ← pickLoan key xs
    let ⟨rs⟩ ← up (readers.mapM (reader · ((key,Kind.buffer) :: p.rest)))
    let give ← deliver xs dest
    return ⟨xs, .seq p.take (.seq (loan f p.rest key rs args) (.seq (.second p.put) give)), 1, 0⟩
  | .stream f key readers args dest limit l r =>
    let p ← pickLoan key xs
    let ⟨rs⟩ ← up (readers.mapM (reader · p.rest))
    let give ← deliver xs dest
    let restore : Code (.pair .word (Packet p.rest)) (layout xs) := .seq (.second p.put) give
    if let some cap := limit then
      let slots := streamLimit f rs cap
      let body := stream f p.rest key rs args slots
      branches build xs l r (.seq p.take (.seq body
        (.branch (.seq restore .inl) (.seq p.put .inr)))) slots
    else
      let yes ← build xs l
      let no ← build xs r
      let other ← no.to yes.ys
      let op ← StreamPrice.inferred f key rs args (.seq restore yes.code) (.seq p.put other)
      return ⟨yes.ys, .seq p.take op, yes.ops + no.ops + 1, max yes.growth no.growth⟩

/-- Count the printed tree, stopping before unsharing a large price.
This limit concerns symbolic size, independently of the numeric bound. -/
private def formulaRoom : Loan.Bound → Nat → Option Nat
  | _, 0 => none
  | .add x y, n+1 | .mul x y, n+1 | .join x y, n+1 =>
    (formulaRoom x n).bind (formulaRoom y)
  | _, n+1 => some n

def build (ts : Types) (lib : Library) (ps : List Procedure) : Nat → Site → Build
  | 0 => fun _ _ _ => throw "pool blocks nested too deeply"
  | depth+1 => fun base xs body => do
    if xs.length > 128 then throw "pool exceeds 128 live owners"
    let site := base.nested body.following
    let mut p : Chunk xs := ⟨xs, .skip, 0, 0⟩
    let mut input := body.tokens
    for _ in [:513] do
      if input.isEmpty then
        if (formulaRoom p.code.plan.steps 16384).isNone ||
            (formulaRoom p.code.portable.plan.steps 16384).isNone then
          throw "inconclusive: symbolic block price exceeds 16384 nodes"
        return p
      let ⟨cmd, rest⟩ ← up (((command ts ps lib p.ys).run input).mapError (site.report input))
      let next ← (step ts ps (build ts lib ps depth site) p.ys cmd).mapError (site.report input)
      p := p.compose { next with code := Block.cut (a := layout p.ys) (b := layout next.ys) next.code }
      input := rest
      if p.ops > 16384 then throw "block exceeds 16384 local operations"
      if p.growth > 16384 then throw "block exceeds 16384 locally requested slots"
      if p.ys.length > 128 then throw "pool exceeds 128 live owners"
    throw "pool block exceeds 512 commands"

abbrev Program := Block unitSize unitSize

private def signature (ts : Types) (input : Bool) : Parser Fields := do
  expect "("
  let mut fields := []
  if ← accept ")" then return []
  for _ in [:64] do
    let byValue ← if input then accept "word" else pure false
    let ty ← if byValue then pure Kind.word else kind ts
    let key ← name
    liftM (fresh fields key)
    fields := (key, ty)::fields
    if ← accept ")" then return fields.reverse
    expect ","
  throw "signature exceeds 64 fields"

private def head (ts : Types) : Parser (String × Fields × Fields × Option Bill × List Debit × List Fact.Clause × Body) := do
  let key ← name
  let params ← signature ts true
  let outputs ← if ← accept "returns" then signature ts false else pure (params.filter (·.2 != .word))
  let budget ← Bill.parse
  let debits ← debitClauses ts outputs
  let clauses ← postconditions ts params outputs
  return (key, params, outputs, budget, debits, clauses, ← block)

/-- Suggest a seal only if the defining module can perform it and it
restores the entire declared result, including any other owners. -/
private def resultHint (ts : Types) (actual outputs : Fields) : String := Id.run do
  for (key,k) in outputs do
    if actual.lookup key == some k then continue
    let .sealed tag _ := k | return ""
    let .ok wrapped := rewrap ts actual key (some tag) | return ""
    let .ok _ := permute wrapped.ys outputs | return ""
    return s!"\nTo return '{tag}', add 'seal {key} as {tag};' at the end of the procedure."
  return ""

/-- The release analysis recovers exact empty sequences, so it can
track words pushed into a fresh local buffer. Project away the trace
and keep its ordinary, unconditional storage semantics. -/
private def withContents {i j : Kind} (p : Code i j) : Code i j :=
  { p with
    summarize := fun fuel m =>
      (p.releases.analysis .published fuel (.pair m .unknown)).map Fact.Mark.fst
    covers := by
      intro env fuel a s root m h
      obtain ⟨out,mem,ok⟩ := p.releases.sound .published env fuel a s (.atom 0)
        root (.pair m .unknown) ⟨h,trivial⟩
      exact ⟨_,List.mem_map.mpr ⟨out,mem,rfl⟩,ok.fst⟩ }

/-- Keep the numeric loop analysis independent of literal suffixes.
Only retry a failed contents proof, checking every clause again. -/
private def postAnalysis {i j : Kind} (p : Code i j) (cs : List Fact.Clause) : Code i j :=
  if cs.any (fun c => match c.bound with | .contents .. => true | _ => false) &&
      !Fact.check i p.flow cs then
    let exactWords := withContents p
    if Fact.check i exactWords.flow cs then exactWords else p
  else p

/-- Report an actual unproved clause, including for multi-clause contracts. -/
def procedures (lib : Library) (tokens : Tokens) (initial : List Procedure := []) (ts : Types := {}) (site : Site := {}) :
    Except String (List Procedure × Tokens) := do
  let mut input := tokens
  let mut ps := initial
  for _ in [:129] do
    let "proc" :: tail := input | return (ps, input)
    let ⟨(key,params,outputs,limit,debits,clauses,body),rest⟩ ← up (((head ts).run tail).mapError (site.report input))
    if lib.names.contains key || ps.any (·.key == key) then throw s!"duplicate function '{key}'"
    let mut p ← (build ts lib ps 32 site params body).mapError (site.report input)
    for (param,k) in params do
      if k == .word then
        let before := p
        let ⟨next,erase⟩ ← discard before.ys param
        p := ⟨next, .seq before.code erase, before.ops, before.growth⟩
    let finish ← (p.to outputs).mapError fun msg =>
      site.report input s!"in '{key}', {msg}{resultHint ts p.ys outputs}"
    let finish := postAnalysis finish clauses
    let inferred := Bill.cached finish
    let proc ← if hInternal : finish.internal = true then
      match yes : Fact.failure (layout params) finish.flow clauses with
      | none =>
        let checked := fun (b : Bill) (paid : b.check finish = true) =>
          Procedure.mk key params outputs ⟨outputs,finish,p.ops,p.growth⟩ rfl b paid clauses
            hInternal (by simp [Fact.check, yes])
        match limit, debits with
        | none, [] => pure (checked inferred (Bill.check_cached finish))
        | _, _ =>
          let b := { (limit.getD inferred) with debits }
          if h : b.check finish = true then pure (checked b h)
          else throw s!"cannot prove budget for '{key}'\ninferred {inferred.describe}\nlimit {b.describe}"
      | some gap => throw (site.report input s!"in '{key}', {gap.explain}")
    else throw (site.report input s!"in '{key}', only a pool may publish results or supply or recover a quota")
    ps := proc :: ps
    input := rest
  throw "more than 128 procedures"

/-- Logical size bounds the initialized prefix of every live buffer
and any outstanding ticket. It says nothing about spare capacity,
which arm of a sum is live, or the values of scalar parameters. -/
private def sizeMark (n : Nat) : Kind → Fact.Mark
  | .buffer => .pair .unknown (.words (Transfer.atMost .unknown n) none)
  | .pending => .pair (Transfer.atMost .unknown n)
      (.pair .unknown (.words (Transfer.atMost .unknown n) none))
  | .pair k l => .pair (sizeMark n k) (sizeMark n l)
  | .sealed _ k => sizeMark n k
  | _ => .unknown

private theorem sizeMark_ok (k : Kind) (a : k.denote) {n : Nat} (size : k.measure.size a ≤ n) :
    Fact.Holds (.atom 0) (sizeMark n k) (k.measure.view a) := by
  induction k with
  | buffer => exact ⟨trivial,Transfer.atMost_ok trivial size,Fact.untracked _ _⟩
  | pending =>
    change a.buf.data.length + a.width ≤ n at size
    exact ⟨Transfer.atMost_ok trivial (by omega),trivial,
      Transfer.atMost_ok trivial (by omega),Fact.untracked _ _⟩
  | pair k l x y =>
    change k.measure.size a.1 + l.measure.size a.2 ≤ n at size
    exact ⟨x a.1 (by omega),y a.2 (by omega)⟩
  | sealed _ _ ih => exact ih a size
  | _ => trivial

/-- Include dispatch in every estimate. Within the linked expansion
budget, price operations at their local extents when buffers can enter
or grow. Keep any better structural estimate or public guarantee. -/
def Procedure.quote (p : Procedure) (n : Nat) : Usage :=
  let direct := ((infer p.body.code.code).cost n).invoke
  let linked :=
    if p.body.code.weight ≤ linkedWeightLimit ∧ (p.body.code.growth ≠ 0 ∨ (layout p.params).storage.arrays) then
      direct.meet (p.body.code.localPrice.call.cost .linked n [sizeMark n (layout p.params)]).direct
    else direct
  linked.meet (p.bill.demand n)

theorem Procedure.quote_le (p : Procedure) (n : Nat) :
    (p.quote n).Le (((infer p.body.code.code).cost n).invoke.meet (p.bill.demand n)) := by
  unfold quote
  split
  · simp only [Usage.Le,Usage.meet,Demand.Le,Demand.meet]
    omega
  · exact .refl _

theorem Procedure.quote_fits (p : Procedure) (n : Nat) :
    (p.quote n).Fits (p.bill.budget n) :=
  ⟨Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..⟩

theorem Procedure.sound (p : Procedure) (a : Value p.params) (s n : Nat)
    (size : (layout p.params).measure.size a ≤ n) :
    ((Prog.call p.body.code.code).run sem a s).2.Le (p.quote n) := by
  have direct := Usage.invoke_mono (p.body.code.sound a s n size)
  apply Usage.le_meet
  · split
    · apply Usage.le_meet direct
      simpa only [PriceMode.target,p.body.code.original,Prog.run] using
        (p.body.code.localPrice.call.sound .linked .original a s n (.atom 0)
          [sizeMark n (layout p.params)] size
          ⟨_,List.mem_singleton_self _,sizeMark_ok _ a size⟩).1
    · exact direct
  · simpa only [implementation, signature, p.body.code.original, Prog.run] using
      ((p.implementation .original).isolated n a s size).1

private def poolBody (lib : Library) (ps : List Procedure) (ts : Types) (site : Site)
    (grants : List Grant) (input : Tokens) :
    Except String {p : Code (layout (Grant.fields grants)) (layout (Grant.fields grants)) //
      p.allowed .pool = true} := do
  let ⟨body,tail⟩ ← up (block.run input)
  unless tail.isEmpty do throw s!"unexpected token after pool '{tail.headD ""}'"
  let xs := Grant.fields grants
  let p ← build ts lib ps 32 site xs body
  if xs.isEmpty && !p.ys.isEmpty then throw s!"pool leaks live owners {p.ys.map Prod.fst}"
  let code ← (p.to xs).mapError fun msg => site.report input s!"pool must return its grants, {msg}"
  if h : code.allowed .pool = true then return ⟨code,h⟩
  throw "only a pool may supply or recover a quota"

def enclose (lib : Library) (ps : List Procedure) (tokens : Tokens) (ts : Types := {})
    (site : Site := {}) : Except String Enclosed :=
  match Grant.parse.run tokens site.report with
  | .error e => .error e
  | .ok (gs,input) => (poolBody lib ps ts site gs input).map fun p => ⟨gs,p.val,p.property⟩

theorem enclose_grants {lib ps tokens ts site p}
    (h : enclose lib ps tokens ts site = .ok p) :
    ∃ input, Grant.parse.run tokens site.report = .ok (p.grants,input) := by
  unfold enclose at h
  cases eq : Grant.parse.run tokens site.report with
  | error e => simp [eq] at h
  | ok pair =>
    obtain ⟨gs,input⟩ := pair
    cases ok : poolBody lib ps ts site gs input <;> simp [eq,ok,Except.map] at h
    subst p
    exact ⟨input,rfl⟩

def compile (lib : Library) (ps : List Procedure) (tokens : Tokens) (ts : Types := {})
    (site : Site := {}) : Except String Program :=
  (enclose lib ps tokens ts site).map Enclosed.program

end Lorenz.Named
