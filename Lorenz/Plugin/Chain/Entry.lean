import Lorenz.Plugin.Pipeline.Entry

/-!
# Two passes with one admission decision and one publication

The first reader of the second pass is the first pass's output. Other
readers and word arguments are supplied in stage order. Both passes
share a single source frame. The intermediate stays live during the
second pass. Only the final result can spend a call credit.
-/
namespace Lorenz.Plugin
open Scalar

structure Chain where
  first : Entry
  last : Entry
  extent : (Pipeline.more first (.last last)).Sized
  /-- This two-pass view prices the intermediate from reader lengths alone. -/
  plain : first.wordIndex = none
  terminal : last.wordIndex = none
  /-- A chain models two ordinary passes with a direct handoff. -/
  direct : first.transfer = none ∧ last.transfer = none

namespace Chain

variable (c : Chain)

abbrev pipeline : Pipeline := .more c.first (.last c.last)
abbrev caps := c.pipeline.caps
abbrev limit := c.first.limit
abbrev cut := c.first.provider.readers.length
abbrev splitAt := c.first.provider.params.length
def readers := c.cut + (c.last.provider.readers.length - 1)
def params := c.splitAt + c.last.provider.params.length
def arity := 4 + c.readers + c.params

/-- Price the second pass at the first pass's published scratch bound.
The first stage pays for dispatch and the validity test. Only the second
needs an allowance for the quota split and publication. -/
def quote (ns : List Nat) : Budget :=
  let left := ns.take c.cut
  let middle := c.first.provider.widthAt left
  let right := middle :: ns.drop c.cut
  ⟨c.first.provider.costAt left + 2 + (c.last.provider.costAt right + 4),
    ns.sum + middle + c.last.provider.widthAt right,1⟩

def admitted (ns : List Nat) (b : Budget) : Bool :=
  if Within ns c.limit c.caps then
    let q := c.quote ns
    decide (q.steps ≤ b.steps ∧ q.cells ≤ b.cells ∧ q.frames ≤ b.frames)
  else false

def run (rs : Stream.Readers) (args : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) : Outcome :=
  if c.admitted (sizes rs) b then
    let a := c.first.provider.run (rs.take c.cut) (args.take c.splitAt)
    if a.2 = 0 then ⟨1,none⟩
    else
      let z := c.last.provider.run (a.1 :: rs.drop c.cut) (args.drop c.splitAt)
      settle z.1 z.2 calls host
  else ⟨0,none⟩

/-- Passing a valid empty list differs from declining to pass any result. -/
def offer (rs : Stream.Readers) (args : List Word) : Option (List Word) :=
  (c.first.offer (rs.take c.cut) (args.take c.splitAt)).bind fun xs =>
    c.last.offer (xs :: rs.drop c.cut) (args.drop c.splitAt)

def publication (rs : Stream.Readers) (args : List Word) (b : Budget) : Publication :=
  if c.admitted (sizes rs) b then ((c.offer rs args).map Publication.offer).getD .invalid
  else .denied

theorem run_publication (rs : Stream.Readers) (args : List Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) :
    c.run rs args b calls host = (c.publication rs args b).finish calls host := by
  let a := c.first.provider.run (rs.take c.cut) (args.take c.splitAt)
  let z := c.last.provider.run (a.1 :: rs.drop c.cut) (args.drop c.splitAt)
  by_cases h : a.2 = 0#32 <;> by_cases k : z.2 = 0#32 <;> cases g : c.admitted (sizes rs) b <;>
    dsimp only [z,a] at h k <;>
    simp [run, publication, offer, Entry.offer, g, h, k, settle_eq, Publication.finish]

end Chain
end Lorenz.Plugin
