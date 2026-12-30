import Lorenz.Wasm.Certificate

/-!
# Common search interface

A proposal is only a label and bytes. Only the validator can turn one
into a deployable artifact. Rank validated bills on their Pareto frontier.
Intermediate estimates may prune a good plan, so a miss is inconclusive.
-/
namespace Lorenz.Wasm

inductive Goal where
  | ops | bytes | stack | control | locals | pages
  deriving DecidableEq, Repr

def Goal.name : Goal → String
  | .ops => "ops"
  | .bytes => "bytes"
  | .stack => "stack"
  | .control => "control"
  | .locals => "locals"
  | .pages => "pages"

def goals : List Goal := [.ops,.bytes,.stack,.control,.locals,.pages]

def Bill.value (b : Bill) : Goal → Nat
  | .ops => b.ops
  | .bytes => b.bytes
  | .stack => b.stack
  | .control => b.control
  | .locals => b.locals
  | .pages => b.pages

def Bill.describe (b : Bill) :=
  String.intercalate " " (goals.map fun g => s!"{g.name}={b.value g}")

def Bill.rank (b : Bill) (g : Goal) : List Nat :=
  [b.value g,b.ops,b.bytes,b.stack,b.control,b.locals,b.pages]

structure Request where
  minimize : Goal := .ops
  minimizeRequest : Bool := false
  limits : List (Goal × Nat) := []
  baseline : Bool := false
  receiptBytes : Option Nat := none

def Request.receiptLimit (r : Request) (bound : Nat) := r.receiptBytes.getD bound

/-- An omitted cap grants exactly the certified amount on that axis. -/
def Request.limit (r : Request) (b : Bill) : Bill :=
  let get := fun key => (r.limits.lookup key).getD (b.value key)
  ⟨⟨get .ops,get .stack,get .control⟩,get .locals,get .pages,get .bytes⟩

structure Proposal where
  label : String
  bytes : ByteArray

structure Artifact (spec : Spec) extends Proposal where
  checked : Certificate spec bytes

def Artifact.bill {spec} (a : Artifact spec) := a.checked.bill

def Artifact.receiptBytes {spec} (a : Artifact spec) := a.checked.reads.bytes

def Artifact.describe {spec} (a : Artifact spec) :=
  let host := if a.checked.target.image.size == 0 then "" else s!" receipt_bytes={a.receiptBytes}"
  s!"{a.label} {a.bill.describe}{host}"

/-- A smaller binary can have a longer reachable receipt. Pruning must
preserve candidates that meet an independent host cap. -/
def Artifact.dominates {spec} (a b : Artifact spec) :=
  decide (a.bill.Fits b.bill ∧ a.receiptBytes ≤ b.receiptBytes)

structure Solution (spec : Spec) (req : Request) where
  best : Artifact spec
  within : best.bill.Fits (req.limit best.bill)
  receiptWithin : best.receiptBytes ≤ req.receiptLimit best.receiptBytes
  frontier : List (Artifact spec)

theorem Solution.run {spec req} (s : Solution spec req) (env : Env) :
    ∃ w left, execute s.best.bytes env (req.limit s.best.bill) = some (w,left) ∧
      spec s.best.checked.target env w := by
  obtain ⟨w,left,exec,_,_,result⟩ := s.best.checked.run env _ s.within
  exact ⟨w,left,exec,result⟩

/-- Retain one representative on ties. -/
def insertBest (dominates : α → α → Bool) (xs : List α) (x : α) : List α :=
  if xs.any (dominates · x) then xs else x :: xs.filter (!dominates x ·)

def explainMiss (req : Request) (bills : List String) : String :=
  let machine := req.limits.map fun (k,v) => s!"{k.name}<={v}"
  let host := req.receiptBytes.toList.map fun n => s!"receipt_bytes<={n}"
  let limits := String.intercalate " " (machine ++ host)
  s!"no validated candidate fits {limits}\n" ++ String.intercalate "\n" bills

/-- Validate explicit submissions first. Each search decides how to
retain verified proposals. The ordinary search prunes as it goes,
whereas a sweep needs to price eligible images before pruning. -/
def validated {spec : Spec} (keep : List (Artifact spec) → Artifact spec → List (Artifact spec))
    (proposals : List Proposal)
    (validate : (bytes : ByteArray) → Except String (Certificate spec bytes))
    (submitted : List Proposal) : Except String (List (Artifact spec)) := do
  let mut images : List (Artifact spec) := []
  -- Explicit submissions must all validate. An invalid file cannot be
  -- hidden by a successful internally generated candidate.
  for plan in submitted do
    let cert ← (validate plan.bytes).mapError (fun e => s!"{plan.label} rejected: {e}")
    let candidate : Artifact spec := ⟨plan,cert⟩
    images := keep images candidate
  let mut failure := "empty target search"
  for plan in proposals do
    match validate plan.bytes with
    | .ok cert =>
      let candidate : Artifact spec := ⟨plan,cert⟩
      images := keep images candidate
    | .error e => failure := e
  if images.isEmpty then throw failure
  return images

def solve {spec : Spec} (req : Request) (proposals : List Proposal)
    (validate : (bytes : ByteArray) → Except String (Certificate spec bytes))
    (submitted : List Proposal := []) :
    Except String (Solution spec req) := do
  let frontier ← validated (insertBest Artifact.dominates) proposals validate submitted
  let ordered := frontier.mergeSort fun x y => !(y.bill.rank req.minimize).lex (x.bill.rank req.minimize)
  for a in ordered do
    if h : a.bill.Fits (req.limit a.bill) then
      if host : a.receiptBytes ≤ req.receiptLimit a.receiptBytes then return ⟨a,h,host,ordered⟩
  throw (explainMiss req (ordered.map Artifact.describe))

end Lorenz.Wasm
