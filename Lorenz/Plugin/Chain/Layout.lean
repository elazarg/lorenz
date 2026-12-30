import Lorenz.Plugin.Chain.Image
import Lorenz.Plugin.Chain.Price
import Lorenz.Plugin.Prepare

/-!
# Reserving the whole two-pass request

Inputs have their usual fixed stride. The intermediate begins after
the external readers and has room for the producer's published width.
The consumer's private limit is at least the stride for external inputs.
Shared memory stays fixed throughout the call.
-/
namespace Lorenz.Plugin.Chain
variable (c : Chain)

def intermediate := c.readers * c.limit
def output := c.intermediate + c.last.limit
def capacity := c.output + c.last.provider.width c.last.limit
def pages := max 1 ((c.capacity + 16383) / 16384)
def work := c.first.provider.cost c.limit + 2 + (c.last.provider.cost c.last.limit + 4)

theorem cut_pos : 0 < c.cut := c.first.positive
theorem readers_pos : 0 < c.readers :=
  Nat.lt_of_lt_of_le c.cut_pos (Nat.le_add_right ..)

theorem limit_le : c.limit ≤ c.last.limit := by rw [c.extent]; exact Nat.le_max_left ..
theorem width_le : c.first.provider.width c.limit ≤ c.last.limit := by
  rw [c.extent]; exact Nat.le_max_right ..

theorem prefix_le {ns : List Nat} (valid : span ns ≤ c.limit) :
    span (ns.take c.cut) ≤ c.limit :=
  span_le.mpr fun k h => span_le.mp valid k (List.mem_of_mem_take h)

theorem middle_le {ns : List Nat} (valid : span ns ≤ c.limit) :
    c.first.provider.widthAt (ns.take c.cut) ≤ c.last.limit :=
  Nat.le_trans (c.first.provider.widthAt_le _ (span_le.mp (c.prefix_le valid))) c.width_le

theorem suffix_le {ns : List Nat} {n : Nat} (valid : span ns ≤ c.limit) (size : n ≤ c.last.limit) :
    span (n :: ns.drop c.cut) ≤ c.last.limit := by
  rw [span_le]
  intro k h
  rcases List.mem_cons.mp h with rfl | tail
  · exact size
  · exact Nat.le_trans (span_le.mp valid _ (List.mem_of_mem_drop tail)) c.limit_le

theorem quote_le_capacity {ns : List Nat} (count : ns.length = c.readers) (valid : span ns ≤ c.limit) :
    (c.quote ns).steps ≤ c.work ∧ (c.quote ns).cells ≤ c.capacity := by
  have left := c.first.provider.costAt_le _ (span_le.mp (c.prefix_le valid))
  have middle := c.middle_le valid
  have right := span_le.mp (c.suffix_le valid middle)
  have words : ns.sum ≤ c.intermediate := by
    rw [intermediate, ← count]
    exact sum_le_regions valid
  exact ⟨Nat.add_le_add (Nat.add_le_add_right left _)
      (Nat.add_le_add_right (c.last.provider.costAt_le _ right) _),
    Nat.add_le_add (Nat.add_le_add words middle) (c.last.provider.widthAt_le _ right)⟩

/-- The price compiler, the ordinary preparations and the combined
extents are checked independently. -/
structure Prepared where
  first : Plugin.Prepared c.first
  last : Plugin.Prepared c.last
  steps : Wasm.Expr
  cells : Wasm.Expr
  fees : c.prices = some (steps,cells)
  clock : c.work < 2^32
  address : c.output < 2^30
  memory : c.pages ≤ 65536 ∧ c.capacity ≤ c.pages * 16384
  locals : c.arity + 2 ≤ Wasm.maxLocals

namespace Prepared
variable {c} (a : Prepared c)

def image : Image :=
  ⟨⟨c.readers,c.arity,c.arity,0,c.limit,c.pages,a.steps,a.cells,.skip,.dense⟩,
   { a.first.plan with placement := .front (c.last.provider.readers.length-1), pages := c.pages },
   { a.last.plan with placement := .back c.cut c.limit, pages := c.pages }⟩

theorem front : a.image.first.scratch = c.intermediate := by
  simp [image, Plan.scratch, a.first.readers, a.first.limit, intermediate, readers, cut, limit]

theorem middle : a.image.last.base 0 = c.intermediate := by
  simp [image, Plan.base, a.last.readers, intermediate, readers]

theorem back : a.image.last.scratch = c.output := by
  simp [image, Plan.scratch, a.last.readers, a.last.limit, output, intermediate, readers]

include a in
theorem limit_lt : c.last.limit < 2^30 := by
  have := a.address
  unfold output at this
  omega

include a in
theorem first_lt : c.limit < 2^32 := by
  have := a.limit_lt
  have := c.limit_le
  omega

end Prepared
end Lorenz.Plugin.Chain
