import Lorenz.Plugin.Correct
import Lorenz.Plugin.InputCost

/-!
# Meter the decoded operations and relate the result to the source

A gate uses a comparison followed by a conditional return. Only the
successful prefix of gates and the first failing gate are executed.
The call instruction costs one operation. The host implementation
has a separate budget.
-/
namespace Lorenz.Plugin
open Wasm

/-- Combine the two prices with the body and fixed instruction count. -/
def totalCost (a b body : Cost) (base : Nat) : Cost :=
  ⟨base + a.ops + b.ops + body.ops, max (max 2 body.stack) (max (a.stack+1) (b.stack+1)),
   max (max 1 body.control) (max a.control b.control)⟩

/-- Computing the longest input precedes all gates. Its stack and
control depths fit within the first comparison. The four checks cost
4 + 3 + 3 + 3 operations plus both prices, and settlement adds up to 12. -/
def Plan.boundFor (p : Plan) (n readers : Nat) : Cost :=
  totalCost p.steps.cost p.cells.cost (p.body.inputCeiling n readers) (p.overhead + 25)

/-- Conservative even when the caller supplies the wrong reader count. -/
def Plan.bound (p : Plan) (n : Nat) : Cost := p.boundFor n 0

/-- Bound a call using the lengths of its individual readers. The gate
and settlement allowances remain those of the deployment. -/
def Plan.boundAt (p : Plan) (ns : List Nat) : Cost :=
  let work := p.body.withInputs ns.length (fun i => ns[i]?.getD 0)
    (p.body.inputCeiling p.limit ns.length)
  totalCost p.steps.cost p.cells.cost work (p.overhead + 25)

private def empty : Cost := ⟨0,0,0⟩

private theorem empty_le (c : Cost) : empty.Le c := by simp [Cost.Le, empty]

private theorem total_le {a b c x y z : Cost} {k limit : Nat} (left : a.Le x) (right : b.Le y)
    (body : c.Le z) (ops : k ≤ limit) : (totalCost a b c k).Le (totalCost x y z limit) := by
  simp only [totalCost,Cost.Le] at *
  omega

theorem Plan.boundAt_le_for (p : Plan) (ns : List Nat) :
    (p.boundAt ns).Le (p.boundFor p.limit ns.length) :=
  total_le (Cost.Le.refl _) (Cost.Le.refl _) (p.body.withInputs_le ..) (Nat.le_refl _)

theorem Plan.boundFor_le (p : Plan) (n readers : Nat) : (p.boundFor n readers).Le (p.bound n) :=
  total_le (Cost.Le.refl _) (Cost.Le.refl _) (p.body.inputCeiling_le n readers) (Nat.le_refl _)

theorem Plan.boundAt_le (p : Plan) (ns : List Nat) : (p.boundAt ns).Le (p.bound p.limit) :=
  (p.boundAt_le_for ns).trans (p.boundFor_le ..)

/-- Count gates, statements and the path taken through settlement.
`getD` is only a totalization for plans that would trap. `Prepared.gates`
and `Prepared.pass` exclude such paths for checked runs. -/
def Plan.tally (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) : Cost :=
  let s := initial rs args steps cells frames calls
  let v := p.gateEnv s.env
  if p.limit < span (sizes rs) then totalCost empty empty empty (p.overhead + 6) else
  let a := p.steps.spent v
  if steps < (p.steps.eval v).getD 0 then totalCost a empty empty (p.overhead + 9) else
  let b := p.cells.spent v
  if cells < (p.cells.eval v).getD 0 then totalCost a b empty (p.overhead + 12) else
  if frames = 0 then totalCost a b empty (p.overhead + 15) else
  let pass := p.body.meter rs s
  let flag := (pass.1.getD s).env p.result
  let tail := if flag = 0 then 5 else if calls = 0 then 8 else 12
  totalCost a b pass.2 (p.overhead + 13 + tail)

/-- Only an admitted call needs an allowance for the body. -/
private theorem Plan.tally_le_total (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) {c : Cost}
    (body : span (sizes rs) ≤ p.limit →
      (p.body.spent rs (initial rs args steps cells frames calls)).Le c) :
    (p.tally rs args steps cells frames calls).Le
      (totalCost p.steps.cost p.cells.cost c (p.overhead + 25)) := by
  let s := initial rs args steps cells frames calls
  let v := p.gateEnv s.env
  have left := p.steps.spent_le v
  have right := p.cells.spent_le v
  unfold tally
  dsimp only
  split
  · exact total_le (empty_le _) (empty_le _) (empty_le _) (by omega)
  split
  · exact total_le left (empty_le _) (empty_le _) (by omega)
  split
  · exact total_le left right (empty_le _) (by omega)
  split
  · exact total_le left right (empty_le _) (by omega)
  exact total_le left right (body (by omega)) (by split <;> (try split) <;> omega)

theorem Plan.tally_le (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word)
    {n : Nat} (le : span (sizes rs) ≤ n ∨ p.limit < span (sizes rs)) :
    (p.tally rs args steps cells frames calls).Le (p.bound n) :=
  p.tally_le_total rs args steps cells frames calls fun _ =>
    p.body.spent_le_inputCeiling rs args steps cells frames calls (n := n) (Nat.zero_le _) (by omega)

theorem Plan.tally_le_boundAt (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) :
    (p.tally rs args steps cells frames calls).Le (p.boundAt (sizes rs)) :=
  p.tally_le_total rs args steps cells frames calls fun size => by
    have known : (sizes rs).length ≤ rs.length := by simp
    apply p.body.spent_le_withInputs rs args steps cells frames calls
      (p.body.spent_le_inputCeiling rs args steps cells frames calls known size) known
    intro i
    simp only [Stream.readAt, sizes, List.getElem?_map]
    cases rs[i]? <;> exact Nat.le_refl _

def Plan.bill (p : Plan) (size : Nat) : Bill :=
  ⟨p.bound p.limit,p.locals,p.pages,size⟩

/-- Read using the structured plan as a grammar, validating every operand
and consuming the entire binary before interpreting the decoded operations. -/
def execute (p : Plan) (bytes : ByteArray) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (host : List Word → Bool) : Option Outcome :=
  match read p bytes with
  | .ok () => p.execute rs args steps cells frames calls host
  | .error _ => none

structure Certificate (e : Entry) (bytes : ByteArray) extends Prepared e where
  decoded : read plan bytes = .ok ()

namespace Certificate
variable {e : Entry} {bytes : ByteArray}

/-- Replay accepts arbitrary vectors of readers. Keep the unrestricted
bill for such uses, including calls outside the declared ABI. -/
def bill (c : Certificate e bytes) : Bill := c.plan.bill bytes.size

/-- A selected module has a fixed reader arity. This permits using every
length slot in its deployment ceiling, including the extra lengths that
would overlap word arguments in a malformed invocation. -/
def deployment (c : Certificate e bytes) : Bill :=
  ⟨c.plan.boundFor c.plan.limit c.plan.readers,c.plan.locals,c.plan.pages,bytes.size⟩

theorem boundAt_le_deployment (c : Certificate e bytes) (ns : List Nat)
    (count : ns.length = e.provider.readers.length) :
    (c.plan.boundAt ns).Le c.deployment.toCost := by
  have h := c.plan.boundAt_le_for ns
  rw [count, ← c.readers] at h
  exact h

theorem tally_le_deployment (c : Certificate e bytes) (rs : Stream.Readers)
    (args : List Word) (steps cells frames calls : Word) (count : rs.length = e.provider.readers.length) :
    (c.plan.tally rs args steps cells frames calls).Le c.deployment.toCost :=
  (c.plan.tally_le_boundAt rs args steps cells frames calls).trans
    (c.boundAt_le_deployment _ (by simpa using count))

theorem deployment_le (c : Certificate e bytes) : c.deployment.toCost.Le c.bill.toCost :=
  c.plan.boundFor_le ..

theorem checked (c : Certificate e bytes) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) :
    execute c.plan bytes rs args steps cells frames calls host =
      some (e.run rs args (allowance steps cells frames) calls.toNat host) ∧
    (c.plan.tally rs args steps cells frames calls).Le c.bill.toCost := by
  constructor
  · rw [execute,c.decoded]
    exact c.correct rs args steps cells frames calls host len count arity
  · exact (c.tally_le_deployment rs args steps cells frames calls count).trans c.deployment_le

end Certificate

def certify {e : Entry} (c : Prepared e) (bytes : ByteArray) :
    Except String (Certificate e bytes) :=
  if bytes.size > Wasm.maxModuleBytes then .error "WebAssembly module too large" else
  match ok : read c.plan bytes with
  | .error msg => .error msg
  | .ok () => .ok ⟨c,ok⟩

/-- Discover the implementation from the submitted bytes. Accept only
a complete match and preserve the first diagnostic if all plans fail. -/
def validate (e : Entry) (bytes : ByteArray) : Except String (Certificate e bytes) := do
  let mut failure := none
  for plan in implementations false e.provider.body do
    match (plan e).bind (certify · bytes) with
    | .ok c => return c
    | .error msg => if failure.isNone then failure := some msg
  throw (failure.getD "no plugin implementation")

end Lorenz.Plugin
