import Lorenz.Plugin.Pipeline.Entry
import Lorenz.Plugin.GateEnv

/-!
# Reservation bounds and two alternating buffers

Source cells cover every pass's scratch, including rolled back writes.
For the physical layout each invocation reads just its predecessor's
retained prefix. Odd and even passes can each share one buffer.
-/
namespace Lorenz.Plugin.Pipeline

def checkSize : (c : Pipeline) → Decidable c.Sized
  | .last _ => isTrue trivial
  | .more e t => by
    let _ := checkSize t
    unfold Sized
    infer_instance

instance (c : Pipeline) : Decidable c.Sized := checkSize c

/-- A conservative upper bound before admission, evaluated at each
helper's own local input limit. -/
def work : Pipeline → Nat
  | .last e => e.provider.cost e.limit + 4
  | .more e t => e.provider.cost e.limit + 2 + t.work

def storage : Pipeline → Nat
  | .last e => e.provider.width e.limit
  | .more e t => e.provider.width e.limit + t.storage

def lanes : Pipeline → Nat × Nat
  | .last e => (e.provider.width e.limit,0)
  | .more e t =>
    let b := t.lanes
    (max (e.provider.width e.limit) b.2, b.1)

variable (c : Pipeline)

def intermediate := c.readers * c.limit
def capacity := c.intermediate + c.storage
def second := c.intermediate + max c.limit c.lanes.1
def footprint := c.second + c.lanes.2
def pages := max 1 ((c.footprint + 16383) / 16384)

theorem prefix_le {ns : List Nat} (valid : span ns ≤ c.limit) :
    span (ns.take c.cut) ≤ c.limit :=
  span_le.mpr fun k h => span_le.mp valid k (List.mem_of_mem_take h)

theorem next_le {e : Entry} {t : Pipeline} {ns : List Nat} {m : Nat}
    (sized : (more e t).Sized) (valid : span ns ≤ e.limit)
    (width : m ≤ e.provider.width e.limit) :
    span (m :: ns.drop e.provider.readers.length) ≤ t.limit := by
  rw [sized.1,span_le]
  intro k h
  rcases List.mem_cons.mp h with rfl | rest
  · exact Nat.le_trans width (Nat.le_max_right ..)
  · exact Nat.le_trans (span_le.mp valid _ (List.mem_of_mem_drop rest)) (Nat.le_max_left ..)

theorem amounts_le {ns : List Nat} (sized : c.Sized) (valid : span ns ≤ c.limit) :
    (c.amounts ns).1 + (2*c.stages + 2) ≤ c.work ∧
    (c.amounts ns).2 ≤ c.storage := by
  induction c generalizing ns with
  | last e =>
    exact ⟨Nat.add_le_add_right (e.provider.costAt_le _ (span_le.mp valid)) _,
      e.provider.widthAt_le _ (span_le.mp valid)⟩
  | more e t ih =>
    have head := span_le.mp (prefix_le (.more e t) valid)
    simp only [cut,first,limit] at head
    have width := e.provider.widthAt_le _ head
    have time := e.provider.costAt_le _ head
    obtain ⟨rest,space⟩ := ih sized.2 (next_le sized valid width)
    simp only [amounts,stages,work,storage]
    exact ⟨by omega, Nat.add_le_add width space⟩

theorem quote_le_capacity {ns : List Nat} (sized : c.Sized) (count : ns.length = c.readers)
    (valid : span ns ≤ c.limit) : (c.quote ns).steps ≤ c.work ∧ (c.quote ns).cells ≤ c.capacity := by
  obtain ⟨steps,cells⟩ := c.amounts_le sized valid
  have inputs : ns.sum ≤ c.intermediate := by
    rw [intermediate,← count]
    exact sum_le_regions valid
  exact ⟨steps,Nat.add_le_add inputs cells⟩

end Lorenz.Plugin.Pipeline
