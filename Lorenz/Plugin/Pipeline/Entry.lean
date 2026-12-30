import Lorenz.Plugin.Publication
import Lorenz.Plugin.Pipeline.Scratch

/-!
# Private passes and a single public result

A pipeline has at least one pass. Each later pass takes the previous
result in reader zero. The other readers and all word arguments come
from the caller in source order. Only adjacent passes need simultaneously live scratch.
-/
namespace Lorenz.Plugin
open Scalar

inductive Pipeline where
  | last (e : Entry)
  | more (e : Entry) (tail : Pipeline)

namespace Pipeline

def first : Pipeline → Entry
  | .last e | .more e _ => e

abbrev limit (c : Pipeline) := c.first.limit
abbrev cut (c : Pipeline) := c.first.provider.readers.length
abbrev splitAt (c : Pipeline) := c.first.provider.params.length

def stages : Pipeline → Nat
  | .last _ => 1
  | .more _ t => t.stages + 1

def readers : Pipeline → Nat
  | .last e => e.provider.readers.length
  | .more e t => e.provider.readers.length + (t.readers - 1)

def params : Pipeline → Nat
  | .last e => e.provider.params.length
  | .more e t => e.provider.params.length + t.params

def arity (c : Pipeline) := 4 + c.readers + c.params

theorem readers_pos (c : Pipeline) : 0 < c.readers := by
  cases c with
  | last e => exact e.positive
  | more e t => exact Nat.lt_of_lt_of_le e.positive (Nat.le_add_right ..)

/-- The external stride never increases. Each helper may also need to
scan a longer intermediate supplied by its predecessor. -/
def Sized : Pipeline → Prop
  | .last _ => True
  | .more e t => t.limit = max e.limit (e.provider.width e.limit) ∧ t.Sized

/-- Sum the pass costs. Reserve the largest live pair of scratch buffers. -/
def amounts : Pipeline → List Nat → List Word → Nat × Scratch
  | .last e, ns, _ => (e.provider.costAt ns, .single (e.provider.widthAt ns))
  | .more e t, ns, args =>
    let left := ns.take e.provider.readers.length
    let width := e.handoffWidth left args
    let rest := t.amounts (width :: ns.drop e.provider.readers.length)
      (args.drop e.provider.params.length)
    (e.provider.costAt left + rest.1, .prepend width rest.2)

def quote (c : Pipeline) (ns : List Nat) (args : List Word) : Budget :=
  let a := c.amounts ns args
  ⟨a.1 + (2 * c.stages + 2), ns.sum + a.2.peak, 1⟩

def admitted (c : Pipeline) (ns : List Nat) (args : List Word) (b : Budget) : Bool :=
  if span ns ≤ c.limit then
    let q := c.quote ns args
    decide (q.steps ≤ b.steps ∧ q.cells ≤ b.cells ∧ q.frames ≤ b.frames)
  else false

theorem admitted_iff (c : Pipeline) (ns : List Nat) (args : List Word) (b : Budget) :
    c.admitted ns args b = true ↔ span ns ≤ c.limit ∧ (c.quote ns args).steps ≤ b.steps ∧
      (c.quote ns args).cells ≤ b.cells ∧ (c.quote ns args).frames ≤ b.frames := by
  by_cases h : span ns ≤ c.limit <;> simp [admitted,h]

def offer : Pipeline → Stream.Readers → List Word → Option (List Word)
  | .last e, rs, args => e.offer rs args
  | .more e t, rs, args =>
    (e.offer (rs.take e.provider.readers.length) (args.take e.provider.params.length)).bind fun xs =>
      t.offer (xs :: rs.drop e.provider.readers.length) (args.drop e.provider.params.length)

def publication (c : Pipeline) (rs : Stream.Readers) (args : List Word) (b : Budget) : Publication :=
  if c.admitted (sizes rs) args b then ((c.offer rs args).map Publication.offer).getD .invalid
  else .denied

def run (c : Pipeline) (rs : Stream.Readers) (args : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) : Outcome :=
  (c.publication rs args b).finish calls host

end Pipeline
end Lorenz.Plugin
