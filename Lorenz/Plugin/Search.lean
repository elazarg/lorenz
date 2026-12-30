import Lorenz.Plugin.Certificate
import Lorenz.Plugin.Emit
import Lorenz.Wasm.Search

/-!
# Select a checked implementation of an open plugin

Each implementation has the same admission and publication semantics.
Rank the checked bytes by the usual target costs, subject to both the
module limits and an optional instruction limit for one request.
-/
namespace Lorenz.Plugin

structure Image (e : Entry) (packing : Packing := .words) (ports : Ports := {}) where
  bytes : ByteArray
  checked : Certificate e bytes packing ports

def Image.bill {e packing ports} (a : Image e packing ports) := a.checked.deployment
def Image.opsAt {e packing ports} (a : Image e packing ports) (ns : List Nat) := (ports.meter (a.checked.plan.boundAt ns)).ops

/-- The request price uses only the length slots available at this arity. -/
theorem Image.opsAt_le {e packing ports} (a : Image e packing ports) (ns : List Nat)
    (count : ns.length = e.provider.readers.length) : a.opsAt ns ≤ a.bill.ops :=
  (a.checked.request_le_deployment ns count).1

structure Selection (e : Entry) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (packing : Packing := .words) (ports : Ports := {}) extends Image e packing ports where
  within : toImage.bill.Fits (req.limit toImage.bill)
  request : toImage.opsAt ns ≤ ops.getD (toImage.opsAt ns)

/-- The instruction allowance covers the actual trace on any contents
of these lengths, even if the source gate refuses the request. -/
theorem Selection.covers {e req ns k packing} (a : Selection e req ns (some k) packing)
    (rs : Stream.Readers) (args : List Wasm.Word) (steps cells frames calls : Wasm.Word)
    (shape : sizes rs = ns) :
    (a.checked.plan.tally rs args steps cells frames calls).ops ≤ k := by
  subst ns
  exact Nat.le_trans (a.checked.plan.tally_le_boundAt rs args steps cells frames calls).1 a.request

private def generate {e : Entry} (ports : Ports) (k : Packing) (p : Prepared e) :
    Except String (Image e k ports) := do
  let bytes := Emit.modulePorts ports k p.plan
  return ⟨bytes,← certifyPorts ports k p bytes⟩

namespace Search

/-- Certification never substitutes another build for a submitted file.
Explicit proposals must each validate before generated plans may compete.
Keep the original order of ties, including the baseline comparison. -/
private def choices {α : Type} (review : ByteArray → Except String α)
    (generate : Bool → List (Except String α)) (baseline : Bool)
    (input : Option ByteArray) (extra : List Wasm.Proposal) : Except String (List α) := do
  if let some bytes := input then return [← review bytes]
  let mut images := []
  for candidate in extra do
    let a ← (review candidate.bytes).mapError (fun msg => s!"{candidate.label} rejected: {msg}")
    images := a :: images
  let mut reason := "no checked plugin implementation"
  for plan in generate baseline do
    match plan with
    | .ok a => images := a :: images
    | .error msg => reason := msg
  if images.isEmpty then throw reason
  return images

/-- Minimize the quote among deployable images. The first minimizer in
deployment order wins ties. Cache every quote during the comparison. -/
def cheapest {α : Type} (allowed : α → Bool) (price : α → Nat) (xs : List α) : Option α :=
  (((xs.filter allowed).map fun a => (a,price a)).minOn? Prod.snd).map Prod.fst

/-- Every feasible competitor gives an upper bound on the returned quote.
In particular, minimizing first cannot discard a solution to a request cap. -/
theorem cheapest_le {α : Type} (allowed : α → Bool) (price : α → Nat)
    (xs : List α) (b : α) (mem : b ∈ xs) (ok : allowed b) :
    ∃ a, cheapest allowed price xs = some a ∧ a ∈ xs ∧ allowed a ∧ price a ≤ price b := by
  let priced := (xs.filter allowed).map fun a => (a,price a)
  have member : (b,price b) ∈ priced := List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨mem,ok⟩,rfl⟩
  obtain ⟨⟨a,v⟩,eq⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := Prod.snd) member)
  obtain ⟨x,h,hx⟩ := List.mem_map.mp (List.minOn?_mem eq)
  cases hx
  have lower := List.apply_get_minOn?_le_of_mem (f := Prod.snd) member
  rw [Option.get_of_eq_some _ eq] at lower
  exact ⟨a,congrArg (Option.map Prod.fst) eq,(List.mem_filter.mp h).1,(List.mem_filter.mp h).2,lower⟩

/-- The same two proof obligations govern one pass and a complete chain.
Filter by both budgets before accepting the first ranked proposal.
A miss only rules out the implementations that were checked. -/
def choose {α : Type} (bill : α → Wasm.Bill) (opsAt : α → List Nat → Nat)
    (review : ByteArray → Except String α) (generate : Bool → List (Except String α))
    (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) :
    Except String {a : α // (bill a).Fits (req.limit (bill a)) ∧
      opsAt a ns ≤ ops.getD (opsAt a ns)} := do
  let images ← choices review generate req.baseline input extra
  let ordered := images.mergeSort fun a b =>
    !((bill b).rank req.minimize).lex ((bill a).rank req.minimize)
  let ranked := if req.minimizeRequest then
      (cheapest (fun a => decide ((bill a).Fits (req.limit (bill a)))) (opsAt · ns) ordered).toList
    else ordered
  let mut least := none
  for a in ranked do
    let cap := req.limit (bill a)
    if h : (bill a).Fits cap then
      let n := opsAt a ns
      if fits : n ≤ ops.getD n then return ⟨a,h,fits⟩
      least := some (min (least.getD n) n)
  if let some n := least then
    throw s!"request at lengths={ns} needs a ceiling of {n} guest operations among fitting builds, --request-ops allows {ops.getD n}"
  let limits := req.limits.map fun (key,value) => s!"{key.name}<={value}"
  let bills := ordered.map fun a => s!"requires {(bill a).describe}"
  throw (String.intercalate "\n" (s!"plugin exceeds target limits {String.intercalate " " limits}" :: bills.eraseDups))

end Search

def selectPorts (ports : Ports) (k : Packing) (e : Entry) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) :
    Except String (Selection e req ns ops k ports) := do
  let ⟨a,h,r⟩ ← Search.choose (Image.bill (e := e) (packing := k) (ports := ports)) Image.opsAt
    (fun bytes => return ⟨bytes,← validatePorts ports k e bytes⟩)
    (fun baseline => (implementations baseline e.provider.body (bits := true)).map fun plan =>
      (plan e).bind (generate ports k))
    req ns ops input extra
  return ⟨a,h,r⟩

def selectWith (k : Packing) (e : Entry) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) :
    Except String (Selection e req ns ops k) :=
  selectPorts {} k e req ns ops input extra

def select (e : Entry) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) :
    Except String (Selection e req ns ops) :=
  selectWith .words e req ns ops input extra

end Lorenz.Plugin
