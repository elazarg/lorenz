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

structure Image (e : Entry) where
  bytes : ByteArray
  checked : Certificate e bytes

def Image.bill {e} (a : Image e) := a.checked.bill
def Image.opsAt {e} (a : Image e) (ns : List Nat) := (a.checked.plan.boundAt ns).ops

structure Selection (e : Entry) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    extends Image e where
  within : toImage.bill.Fits (req.limit toImage.bill)
  request : toImage.opsAt ns ≤ ops.getD (toImage.opsAt ns)

/-- The instruction allowance covers the actual trace on any contents
of these lengths, even if the source gate refuses the request. -/
theorem Selection.covers {e req ns k} (a : Selection e req ns (some k))
    (rs : Stream.Readers) (args : List Wasm.Word) (steps cells frames calls : Wasm.Word)
    (shape : sizes rs = ns) :
    (a.checked.plan.tally rs args steps cells frames calls).ops ≤ k := by
  subst ns
  exact Nat.le_trans (a.checked.plan.tally_le_boundAt rs args steps cells frames calls).1 a.request

private def generate {e : Entry} (p : Prepared e) : Except String (Image e) := do
  let bytes := Emit.module p.plan
  return ⟨bytes,← certify p bytes⟩

private def choices (e : Entry) (baseline : Bool) (input : Option ByteArray)
    (extra : List Wasm.Proposal) : Except String (List (Image e)) := do
  if let some bytes := input then
    -- Certification never substitutes different bytes for a submission.
    return [⟨bytes,← validate e bytes⟩]
  let mut images := []
  for candidate in extra do
    let c ← (validate e candidate.bytes).mapError (fun msg => s!"{candidate.label} rejected: {msg}")
    images := (⟨candidate.bytes,c⟩ : Image e) :: images
  let mut reason := "no checked plugin implementation"
  for plan in (if baseline then [prepare] else [prepare,prepareOptimized]) do
    match (plan e).bind generate with
    | .ok a => images := a :: images
    | .error msg => reason := msg
  if images.isEmpty then throw reason
  return images

/-- Filter by both budgets before accepting the first ranked proposal.
A miss only rules out the implementations that were checked. -/
def select (e : Entry) (req : Wasm.Request) (ns : List Nat) (ops : Option Nat)
    (input : Option ByteArray) (extra : List Wasm.Proposal) :
    Except String (Selection e req ns ops) := do
  let images ← choices e req.baseline input extra
  let ordered := images.mergeSort fun a b =>
    !(b.bill.rank req.minimize).lex (a.bill.rank req.minimize)
  let mut least := none
  for a in ordered do
    let cap := req.limit a.bill
    if h : a.bill.Fits cap then
      let n := a.opsAt ns
      if fits : n ≤ ops.getD n then return ⟨a,h,fits⟩
      least := some (min (least.getD n) n)
  if let some n := least then
    throw s!"request at lengths={ns} needs a ceiling of {n} guest operations among fitting builds, --request-ops allows {ops.getD n}"
  let limits := req.limits.map fun (key,value) => s!"{key.name}<={value}"
  let bills := ordered.map fun a => s!"requires {a.bill.describe}"
  throw (String.intercalate "\n" (s!"plugin exceeds target limits {String.intercalate " " limits}" :: bills.eraseDups))

end Lorenz.Plugin
