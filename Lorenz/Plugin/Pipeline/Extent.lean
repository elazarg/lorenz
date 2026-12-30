import Lorenz.Plugin.Pipeline.Entry
import Lorenz.Plugin.GateEnv

/-!
# Reservation bounds and two alternating buffers

Only adjacent pass outputs need to coexist. Their peak is bounded
by the sum of the largest odd and even widths. The physical layout
reserves both buffers for the entire invocation.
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

def lanes : Pipeline → Nat × Nat
  | .last e => (e.provider.width e.limit,0)
  | .more e t =>
    let b := t.lanes
    (max (e.provider.width e.limit) b.2, b.1)

variable (c : Pipeline)

def intermediate := c.readers * c.limit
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

theorem amounts_le (args : List Scalar.Word) {ns : List Nat} (sized : c.Sized) (valid : span ns ≤ c.limit) :
    (c.amounts ns args).1 + (2*c.stages + 2) ≤ c.work ∧
    (c.amounts ns args).2.first ≤ c.lanes.1 ∧
    (c.amounts ns args).2.peak ≤ c.lanes.1 + c.lanes.2 := by
  induction c generalizing ns args with
  | last e =>
    have h := e.provider.widthAt_le _ (span_le.mp valid)
    exact ⟨Nat.add_le_add_right (e.provider.costAt_le _ (span_le.mp valid)) _,h,h⟩
  | more e t ih =>
    have head := span_le.mp (prefix_le (.more e t) valid)
    simp only [cut,first,limit] at head
    have width := Nat.le_trans (e.handoffWidth_le _ args) (e.provider.widthAt_le _ head)
    have time := e.provider.costAt_le _ head
    obtain ⟨rest,front,space⟩ := ih (args.drop e.provider.params.length) sized.2 (next_le sized valid width)
    simp only [amounts,stages,work,lanes,Scratch.prepend]
    exact ⟨by omega,by omega,by omega⟩

theorem quote_le_capacity (args : List Scalar.Word) {ns : List Nat} (sized : c.Sized) (count : ns.length = c.readers)
    (valid : span ns ≤ c.limit) : (c.quote ns args).steps ≤ c.work ∧ (c.quote ns args).cells ≤ c.footprint := by
  obtain ⟨steps,_,cells⟩ := c.amounts_le args sized valid
  have inputs : ns.sum ≤ c.intermediate := by
    rw [intermediate,← count]
    exact sum_le_regions valid
  refine ⟨steps,?_⟩
  simp only [quote,footprint,second]
  omega

end Lorenz.Plugin.Pipeline
