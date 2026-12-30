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
  | .last e => e.maxCost + 4
  | .more e t => e.maxCost + 2 + t.work + e.transferSteps e.maxWidth

def lanes : Pipeline → Nat × Nat
  | .last e => (e.maxWidth,0)
  | .more e t =>
    let b := t.lanes
    (max (e.maxWidth) b.2, b.1)

variable (c : Pipeline)

def intermediate := Caps.base c.caps c.limit c.readers
def second := c.intermediate + max (if c.caps = [] then c.limit else 0) c.lanes.1
def footprint := c.second + c.lanes.2
def pages := max 1 ((c.footprint + 16383) / 16384)

/-- Split an admitted tuple at a stage boundary. The next stage gets
a fresh first slot and exactly the unconsumed suffix of the host tuple. -/
private theorem partition {cs ds ns : List Nat} {m cap : Nat}
    (ne : cs ≠ []) (ok : Caps.allows (cs ++ ds) ns = true) (le : m ≤ cap) :
    Caps.allows cs (ns.take cs.length) = true ∧
    Caps.allows (cap :: ds) (m :: ns.drop cs.length) = true := by
  obtain ⟨len,fits⟩ := (Caps.allows_iff (by simp [ne])).mp ok
  rw [List.length_append] at len
  constructor
  · apply (Caps.allows_iff ne).mpr
    refine ⟨by simp [len],fun i => ?_⟩
    by_cases hi : i < cs.length
    · simpa only [List.getElem?_take_of_lt hi, List.getElem?_append_left hi] using fits i
    · rw [List.getElem?_eq_none (by simp [len]; omega)]
      exact Nat.zero_le _
  · apply (Caps.allows_iff (by simp)).mpr
    refine ⟨by simp [len],fun i => ?_⟩
    cases i with
    | zero => exact le
    | succ i =>
      have h := fits (cs.length + i)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h
      simpa only [List.getElem?_cons_succ, List.getElem?_drop] using h

private theorem split_inputs {e : Entry} {t : Pipeline} {ns : List Nat} {m : Nat}
    (sized : (more e t).Sized) (valid : Within ns e.limit (more e t).caps)
    (width : m ≤ e.maxWidth) :
    Caps.allows e.caps (ns.take e.provider.readers.length) = true ∧
    Caps.allows t.caps (m :: ns.drop e.provider.readers.length) = true := by
  rcases sized.1.2 with ⟨left,right⟩ | ⟨len,head⟩
  · simp [left,right]
  have ne : e.caps ≠ [] := List.ne_nil_of_length_pos (len.symm ▸ e.positive)
  have eq : e.maxWidth :: t.caps.drop 1 = t.caps := by
    cases h : t.caps <;> simp [h] at head ⊢
    exact head.symm
  have h := partition (ds := t.caps.drop 1) ne valid.2 width
  rwa [len,eq] at h

theorem prefix_le {e : Entry} {t : Pipeline} {ns : List Nat}
    (sized : (more e t).Sized) (valid : Within ns e.limit (more e t).caps) :
    Within (ns.take e.provider.readers.length) e.limit e.caps :=
  ⟨span_le.mpr fun k h => span_le.mp valid.1 k (List.mem_of_mem_take h),
    (split_inputs sized valid (Nat.le_refl _)).1⟩

theorem next_le {e : Entry} {t : Pipeline} {ns : List Nat} {m : Nat}
    (sized : (more e t).Sized) (valid : Within ns e.limit (more e t).caps)
    (width : m ≤ e.maxWidth) :
    Within (m :: ns.drop e.provider.readers.length) t.limit t.caps := by
  refine ⟨?_,(split_inputs sized valid width).2⟩
  rw [sized.1.1,span_le]
  intro k h
  rcases List.mem_cons.mp h with rfl | rest
  · exact Nat.le_trans width (Nat.le_max_right ..)
  · exact Nat.le_trans (span_le.mp valid.1 _ (List.mem_of_mem_drop rest)) (Nat.le_max_left ..)

theorem first_le {ns : List Nat} (sized : c.Sized) (valid : Within ns c.limit c.caps)
    (count : ns.length = c.readers) : Within (ns.take c.cut) c.limit c.first.caps := by
  cases c with
  | last e =>
    rw [List.take_of_length_le (show ns.length ≤ (last e).cut from Nat.le_of_eq count)]
    exact valid
  | more e t => exact prefix_le sized valid

theorem amounts_le (args : List Scalar.Word) {ns : List Nat} (sized : c.Sized) (valid : Within ns c.limit c.caps) :
    (c.amounts ns args).1 + (2*c.stages + 2) ≤ c.work ∧
    (c.amounts ns args).2.first ≤ c.lanes.1 ∧
    (c.amounts ns args).2.peak ≤ c.lanes.1 + c.lanes.2 := by
  induction c generalizing ns args with
  | last e =>
    have h := Nat.le_trans (e.handoffWidth_le ns args) (Caps.width_le e.provider valid)
    exact ⟨Nat.add_le_add_right (Caps.cost_le e.provider valid) _,h,h⟩
  | more e t ih =>
    have head := prefix_le sized valid
    have width : e.handoffWidth (ns.take e.provider.readers.length) args ≤ e.maxWidth :=
      Nat.le_trans (e.handoffWidth_le _ args) (Caps.width_le _ head)
    have time : e.provider.costAt (ns.take e.provider.readers.length) ≤ e.maxCost :=
      Caps.cost_le e.provider head
    have transfer := e.transferSteps_mono width
    obtain ⟨rest,front,space⟩ := ih (args.drop e.provider.params.length) sized.2 (next_le sized valid width)
    simp only [amounts,stages,work,lanes,Scratch.prepend]
    exact ⟨by omega,by omega,by omega⟩

theorem quote_le_capacity (args : List Scalar.Word) {ns : List Nat} (sized : c.Sized) (count : ns.length = c.readers)
    (valid : Within ns c.limit c.caps) : (c.quote ns args).steps ≤ c.work ∧ (c.quote ns args).cells ≤ c.footprint := by
  obtain ⟨steps,_,cells⟩ := c.amounts_le args sized valid
  have inputs : ns.sum ≤ c.intermediate := by
    rw [intermediate,← count]
    exact Caps.sum_le valid
  refine ⟨steps,?_⟩
  simp only [quote,footprint,second]
  omega

end Lorenz.Plugin.Pipeline
