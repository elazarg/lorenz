import Lorenz.Plugin.Pipeline.Arguments
import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.Pipeline.Extent
import Lorenz.Plugin.Pipeline.Price
import Lorenz.Plugin.Prepare

/-!
# One layout for the whole request

Only the gate holds all external arguments. Each stage receives a
contiguous slice of the external lengths and scalar parameters. The
previous destination becomes the next input. The two destinations swap.
-/
namespace Lorenz.Plugin.Pipeline

structure Buffers where
  stride : Nat
  origin : Nat
  dest : Nat
  spare : Nat

def Buffers.next (b : Buffers) : Buffers := ⟨b.stride,b.dest,b.spare,b.dest⟩

def Buffers.place (b : Buffers) (s : Slots) : Placement :=
  .routed b.origin s.prior b.stride b.dest

def buffers (c : Pipeline) : Buffers := ⟨c.limit,0,c.intermediate,c.second⟩

inductive Lowered : Pipeline → Type where
  | last {e} (a : Plugin.Prepared e) : Lowered (.last e)
  | more {e t} (a : Plugin.Prepared e) (rest : Lowered t) : Lowered (.more e t)

def atCall {e} (a : Plugin.Prepared e) (s : Slots) (b : Buffers) (pages : Nat) : Call :=
  ⟨a.plan.atSite (b.place s) pages,s.args a.plan⟩

def Lowered.route {c} (g : Plan) (s : Slots) (b : Buffers) : Lowered c → Route
  | .last a => .last (atCall a s b g.pages)
  | .more a rest => .more (atCall a s b g.pages)
      (rest.route g (s.next g.arity a.plan) b.next)

/-- Routed passes currently share one stride. A helper specialized to
smaller per-reader limits needs those limits tested by its wrapper. -/
def uniform : Pipeline → Bool
  | .last e => e.caps.isEmpty
  | .more e t => e.caps.isEmpty && t.uniform

/-- The resource checks separate the logical source bill from the
address limits of the selected physical layout. -/
structure Prepared (c : Pipeline) where
  code : Lowered c
  saves : Batches
  steps : Wasm.Expr
  cells : Wasm.Expr
  share : Bool
  fees : c.prices share = some ⟨saves.all,steps,cells⟩
  early : saves.late = [] ∨ readsBelow (c.arity + saves.early.length) steps = true
  sized : c.Sized
  stride : c.uniform = true
  clock : c.work < 2^32
  address : c.second < 2^30
  memory : c.pages ≤ 65536 ∧ c.footprint ≤ c.pages * 16384
  locals : c.arity + saves.all.length + 2 ≤ Wasm.maxLocals

namespace Prepared
variable {c : Pipeline} (a : Prepared c)

def gate : Plan :=
  ⟨c.readers,c.arity,c.arity+a.saves.all.length,0,c.limit,c.pages,a.steps,a.cells,.skip,.dense,[]⟩

def image : Image :=
  ⟨a.gate,a.saves,a.code.route a.gate (Slots.start a.gate) c.buffers⟩

include a in
theorem room : c.footprint < 2^32 := by
  have := a.memory
  omega

include a in
theorem first_lt : c.limit < 2^32 := by
  have h := a.address
  unfold second at h
  omega

end Prepared
end Lorenz.Plugin.Pipeline
