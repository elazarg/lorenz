import Lorenz.Plugin.Lookup.Relink

/-!
# Installing a stream at a previously booked price

First elaborate both graphs, including every supplier declaration.
An installation then asks for new proofs about the resolved stream body.
The client keeps its old public prices. Rebuilding the graph after a
later swap reruns the proofs on the newly resolved bodies.
-/
namespace Lorenz.Plugin.Fit
open Modules
open System (FilePath)

/-- All rates refer to reader positions. Retain the diagonal as well,
since a consumer may have chosen a uniform ceiling. -/
structure Price where
  steps : Loan.Bound
  width : Loan.Bound
  bySteps : Option Stream.Rates
  byWidth : Option Stream.Rates
  deriving DecidableEq

def price (f : Stream.Func) : Price :=
  ⟨f.work.bill,f.output.bill,f.stepRates,f.widthRates⟩

private def limit (common : Loan.Bound) : Option Stream.Rates → Stream.Budget.Ceiling
  | none => .common common
  | some terms => .readers terms

/-- The evidence is indexed by the actual supplier's resolved code,
including the private word helpers and loan calls it closed over. -/
structure Proofs (f : Stream.Func) where
  work : Stream.Work f.readers f.params f.body
  output : Stream.Width f.readers f.params f.body
  bySteps : Option (Stream.RateQuote f.body true f.readers.length work.bill)
  byWidth : Option (Stream.RateQuote f.body false f.readers.length output.bill)

def Proofs.install {f : Stream.Func} (q : Proofs f) : Stream.Func :=
  { f with work := q.work, output := q.output, bySteps := q.bySteps, byWidth := q.byWidth }

theorem Proofs.pass {f : Stream.Func} (q : Proofs f) (rs : Stream.Readers) (args : List Scalar.Word) :
    q.install.pass rs args = f.pass rs args := rfl

theorem Proofs.run {f : Stream.Func} (q : Proofs f) (rs : Stream.Readers) (args : List Scalar.Word) :
    q.install.run rs args = f.run rs args := rfl

/-- Both prices bound the original supplier pass, including intermediate
writes later rolled back and ragged inputs of arbitrary lengths. -/
theorem Proofs.covered {f : Stream.Func} (q : Proofs f) {p : Price} (bound : price q.install = p)
    (rs : Stream.Readers) (args : List Scalar.Word) :
    let ns := rs.map List.length
    (f.pass rs args).2.Le (.tick (Stream.amount p.steps p.bySteps ns)) ∧
      (f.pass rs args).1.sink.high ≤ Stream.amount p.width p.byWidth ns := by
  subst p
  exact q.install.pass_priced rs args

/-- Use the ordinary step and peak scratch checks directly on the parsed
body. Asking for the target ceiling also permits goal-directed width proofs
that the default inference heuristic might skip. -/
def prove (f : Stream.Func) (p : Price) : Except String {q : Proofs f // price q.install = p} := do
  if same : price f = p then
    return ⟨⟨f.work,f.output,f.bySteps,f.byWidth⟩,same⟩
  let ⟨w,ws⟩ ← (Stream.Budget.steps f.name f.readers f.params f.body
    (.publish (limit p.steps p.bySteps))).mapError (s!"'{f.name}' pass price unproved: {·}")
  let ⟨o,os⟩ ← (Stream.Budget.width f.name f.readers f.params f.body
    (some (limit p.width p.byWidth))).mapError (s!"'{f.name}' width unproved: {·}")
  let q : Proofs f := ⟨w,o,ws,os⟩
  if ok : price q.install = p then return ⟨q,ok⟩
  throw s!"'{f.name}' could not retain the old prices"

/-- Installation promises are scoped by defining module and export name.
A re-export carries the original binding. Unrelated private declarations
may use the same spelling. -/
abbrev Prices := List ((FilePath × String) × Price)

private def bind (prices : Prices) (b : Binding) : Except String Binding :=
  match b.decl with
  | .stream f =>
    match prices.lookup (b.origin,f.name) with
    | none => .ok b
    | some p => (prove f p).map fun q => { b with decl := .stream q.val.install }
  | _ => .ok b

private def project (prices : Prices) (item : FilePath × Project) :
    Except String (FilePath × Project) :=
  (item.2.entries.mapM (bind prices)).map fun entries => (item.1,{item.2 with entries})

private def install (prices : Prices) (raw : Registry) : Except String Registry :=
  raw.mapM (project prices)

structure State where
  files : List SourceFile
  prices : Prices := []

/-- Elaborate the original declarations first, with no changes to
tokens, origins, visibility, or the dependencies of any procedure. -/
def State.registry (s : State) : Except String Registry := do
  install s.prices (← Modules.registry s.files)

private theorem sourceOf {α : Type 1} {xs ys : List α} {f : α → Except String α}
    {y : α} (ok : xs.mapM f = .ok ys) (mem : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases hx : f x with
    | error e => rw [hx] at ok; contradiction
    | ok a =>
      rw [hx] at ok
      cases hs : xs.mapM f with
      | error e => rw [hs] at ok; contradiction
      | ok as' =>
        rw [hs] at ok
        cases ok
        rcases List.mem_cons.mp mem with rfl | rest
        · exact ⟨x,List.mem_cons_self,hx⟩
        · obtain ⟨b,hb,h⟩ := ih hs rest
          exact ⟨b,List.mem_cons_of_mem x hb,h⟩

private theorem original {prices : Prices} {b : Binding} {home : FilePath} {f : Stream.Func}
    (ok : bind prices b = .ok ⟨home,.stream f⟩) :
    ∃ (g : Stream.Func) (q : Proofs g), b = ⟨home,.stream g⟩ ∧ q.install = f ∧
      price f = (prices.lookup (home,g.name)).getD (price g) := by
  obtain ⟨path,decl⟩ := b
  cases decl with
  | stream g =>
    cases hit : prices.lookup (path,g.name) with
    | none =>
      simp only [bind,hit] at ok
      cases ok
      exact ⟨f,⟨f.work,f.output,f.bySteps,f.byWidth⟩,rfl,rfl,by rw [hit]; rfl⟩
    | some p =>
      simp only [bind,hit] at ok
      cases h : prove g p with
      | error e => rw [h] at ok; contradiction
      | ok q =>
        rw [h] at ok
        cases ok
        exact ⟨g,q.val,rfl,rfl,by rw [hit]; exact q.property⟩
  | _ => cases ok

/-- Every installed stream comes from the same module in the checked
registry, with the same body and bindings. Only its proofs and prices
can differ. This includes the project compiled by the command. -/
theorem State.source {s : State} {view : Registry} (ok : s.registry = .ok view)
    {path home : FilePath} {p : Project} (seen : (path,p) ∈ view)
    {f : Stream.Func} (member : ⟨home,.stream f⟩ ∈ p.entries) :
    ∃ (raw : Registry) (origin : Project) (g : Stream.Func) (q : Proofs g),
      Modules.registry s.files = .ok raw ∧ (path,origin) ∈ raw ∧
      (⟨home,.stream g⟩ : Binding) ∈ origin.entries ∧ q.install = f ∧
      price f = (s.prices.lookup (home,g.name)).getD (price g) := by
  unfold State.registry at ok
  cases graph : Modules.registry s.files with
  | error msg => rw [graph] at ok; contradiction
  | ok raw =>
    rw [graph] at ok
    change raw.mapM (project s.prices) = .ok view at ok
    obtain ⟨⟨k,origin⟩,present,installed⟩ := sourceOf ok seen
    simp only [project] at installed
    cases selected : origin.entries.mapM (bind s.prices) with
    | error msg => rw [selected] at installed; contradiction
    | ok entries =>
      rw [selected] at installed
      cases installed
      obtain ⟨b,hb,h⟩ := sourceOf selected member
      obtain ⟨g,q,rfl,body,bill⟩ := original h
      exact ⟨raw,origin,g,q,rfl,present,hb,body,bill⟩

private def extend (previous : Prices) (raw : Registry) (spec impl : Project) :
    Except String Prices := do
  let mut prices := previous.filter fun item => (raw.lookup item.1.1).isSome
  for old in spec.lib.streams do
    let some b := impl.find? old.name | throw s!"missing stream '{old.name}'"
    let .stream f := b.decl | throw s!"'{old.name}' must remain a stream"
    unless Replacement.signatureStream f == Replacement.signatureStream old do
      throw s!"'{old.name}' changed stream signature"
    unless Replacement.layoutsFit f.rows old.rows do
      throw s!"'{old.name}' changed the record fields or their order"
    let id := (b.origin,f.name)
    if let some prior := prices.lookup id then
      if prior != price old then throw s!"conflicting installation prices for '{old.name}'"
    else prices := (id,price old) :: prices
  return prices

/-- The exact next graph and project are used by the command after the
swap. All effective gates must compare in both directions, even in the
absence of an offer-equality request. -/
structure Change (before : State) (provider : List SourceFile) (key : FilePath) (strict : Bool)
    extends Named.Clients where
  after : State
  message : String
  gates : Lookup.relink toClients strict = .ok true
  checked : ∃ entry imports plan raw declared spec impl rest,
    before.registry = .ok ((entry,client) :: imports) ∧
    imports.lookup key = some spec ∧
    Modules.rewire before.files provider key = .ok plan ∧
    Modules.registry plan.sources = .ok raw ∧
    raw.lookup plan.target = some declared ∧
    extend before.prices raw spec declared = .ok after.prices ∧
    after.files = plan.sources ∧
    after.registry = .ok ((entry,candidate) :: rest) ∧
    rest.lookup plan.target = some impl ∧ Named.Compatible impl spec

abbrev Compare := ∀ (new old : Project), Except String {_msg : String // Named.Compatible new old}

private def checked {α : Type u} (r : Except String α) : Except String {x // r = .ok x} :=
  match r with
  | .ok a => .ok ⟨a,rfl⟩
  | .error e => .error e

private def lookup (r : Registry) (key : FilePath) (msg : String) :
    Except String {p // r.lookup key = some p} :=
  match r.lookup key with
  | some p => .ok ⟨p,rfl⟩
  | none => .error msg

def change (before : State) (provider : List SourceFile) (key : FilePath) (strict : Bool)
    (compare : Compare) : Except String (Change before provider key strict) := do
  let ⟨(entry,client) :: imports,orig⟩ ← checked before.registry | throw "empty dependency graph"
  if entry == key then throw "cannot replace the client itself"
  unless client.tail.head? == some "plugin" do throw "--fit requires a plugin"
  let ⟨spec,prior⟩ ← lookup imports key "reference library is not an import of the client"
  let ⟨⟨plan,swap⟩⟩ ← (checked (Modules.rewire before.files provider key)).map ULift.up
  let ⟨raw,source⟩ ← checked (Modules.registry plan.sources)
  let missing := "replacement absent from rebuilt graph"
  let ⟨declared,found⟩ ← lookup raw plan.target missing
  let ⟨⟨prices,added⟩⟩ ← (checked (extend before.prices raw spec declared)).map ULift.up
  let next : State := ⟨plan.sources,prices⟩
  let ⟨(path,candidate) :: rest,rebuilt⟩ ← checked (install prices raw)
    | throw "empty dependency graph"
  if same : entry = path ∧ client.tail = candidate.tail then
    let ⟨impl,supplied⟩ ← lookup rest plan.target missing
    let ⟨ok⟩ ← (compare impl spec).map ULift.up
    let pair : Named.Clients := ⟨client,candidate,same.2⟩
    let ⟨⟨true,gates⟩⟩ ← (checked (Lookup.relink pair strict)).map ULift.up
      | throw "--fit cannot prove identical admission gates"
    have view : next.registry = .ok ((entry,candidate) :: rest) := by
      simp only [State.registry,next,source,same.1]
      exact rebuilt
    return ⟨pair,next,ok.val,gates,entry,imports,plan,raw,declared,spec,impl,rest,
      orig,prior,swap,source,found,added,rfl,view,supplied,ok.property⟩
  throw "relink changed the client plugin source"

end Lorenz.Plugin.Fit
