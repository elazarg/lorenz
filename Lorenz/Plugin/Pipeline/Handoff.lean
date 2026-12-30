import Lorenz.Plugin.Pipeline.Layout
import Lorenz.Plugin.Memory

/-!
# Alternating scratch without copying readers

The first reader may sit on either side of the current destination.
All later readers lie below both buffers, including inputs reserved for
later passes. A pass can therefore hand its retained prefix to the next
one, even when it used the rest of its destination for temporary writes.
-/
namespace Lorenz.Plugin.Pipeline
open Memory (Staged Contains Words Separate)
open Wasm (Word)
open Lorenz.Stream (readAt Readers)

/-- The two lanes bound all remaining writes of each parity. The previous
output can occupy more of the spare buffer than any remaining pass needs,
so its actual extent is checked independently. -/
structure Buffers.Ready (b : Buffers) (s : Slots) (c : Pipeline) (pages : Nat)
    (mem : Words) (rs : Readers) : Prop where
  count : rs.length = c.readers
  pageLimit : pages ≤ 65536
  destAddr : b.dest < 2^30
  spareAddr : b.spare < 2^30
  destRoom : b.dest + c.lanes.1 ≤ pages * 16384
  spareRoom : b.spare + c.lanes.2 ≤ pages * 16384
  apart : b.dest + c.lanes.1 ≤ b.spare ∨ b.spare + c.lanes.2 ≤ b.dest
  head : Contains mem b.origin (readAt rs 0)
  headRoom : b.origin + (readAt rs 0).length ≤ pages * 16384
  clear : b.origin + (readAt rs 0).length ≤ b.dest ∨ b.dest + c.lanes.1 ≤ b.origin
  tail : ∀ r, r+1 < c.readers →
    let base := (s.prior+r) * b.stride
    let xs := readAt rs (r+1)
    xs.length ≤ b.stride ∧ base + b.stride ≤ b.dest ∧ base + b.stride ≤ b.spare ∧
      Contains mem base xs

theorem Prepared.ready {c : Pipeline} (a : Prepared c) {mem : Words} {rs : Readers}
    (count : rs.length = c.readers) (size : span (sizes rs) ≤ c.limit)
    (loaded : Staged a.image.gate mem rs) :
    c.buffers.Ready (Slots.start a.gate) c c.pages mem rs := by
  have fit := a.memory.2
  have small := a.address
  have first : c.intermediate + c.lanes.1 ≤ c.second :=
    Nat.add_le_add_left (Nat.le_max_right ..) _
  have room : c.intermediate + c.lanes.1 ≤ c.pages * 16384 :=
    Nat.le_trans first (Nat.le_trans (Nat.le_add_right ..) fit)
  have len (r : Nat) := Nat.le_trans (Stream.length_readAt rs r _ (bounded rs)) size
  have region (r : Nat) (h : r < c.readers) : r*c.limit + c.limit ≤ c.intermediate :=
    a.image.gate.reader_end h rfl rfl
  have low : (readAt rs 0).length ≤ c.intermediate :=
    Nat.le_trans (len 0) (by simpa using region 0 c.readers_pos)
  refine ⟨count,a.memory.1,?_,small,room,fit,.inl first,?_,?_,.inl ?_,?_⟩
  · change c.intermediate < 2^30
    omega
  · simpa only [Prepared.image,Prepared.gate,Plan.base,Caps.base_nil,Nat.zero_mul,buffers]
      using loaded 0 c.readers_pos
  · change 0 + _ ≤ _
    omega
  · simpa only [buffers,Nat.zero_add] using low
  · intro r hr
    change (readAt rs (r+1)).length ≤ c.limit ∧
      (1+r)*c.limit+c.limit ≤ c.intermediate ∧ (1+r)*c.limit+c.limit ≤ c.second ∧
      Contains mem ((1+r)*c.limit) (readAt rs (r+1))
    rw [Nat.add_comm 1 r]
    exact ⟨len _,region _ hr,Nat.le_trans (region _ hr) (Nat.le_add_right ..),loaded _ hr⟩

namespace Buffers.Ready
variable {b : Buffers} {s : Slots} {c : Pipeline} {pages : Nat} {mem : Words} {rs : Readers}

private theorem cutBound (c : Pipeline) : c.cut ≤ c.readers := by
  cases c with
  | last e => exact Nat.le_refl _
  | more e t => exact Nat.le_add_right ..

private theorem width (c : Pipeline) : c.first.provider.width c.limit ≤ c.lanes.1 := by
  cases c with
  | last e => exact Nat.le_refl _
  | more e t => exact Nat.le_max_left ..

theorem address (h : b.Ready s c pages mem rs) (a : Plugin.Prepared c.first) :
    (a.plan.atSite (b.place s) pages).scratch < 2^30 := h.destAddr

theorem room (h : b.Ready s c pages mem rs) (a : Plugin.Prepared c.first) :
    pages ≤ 65536 ∧ (a.plan.atSite (b.place s) pages).scratch +
      c.first.provider.width c.limit ≤ pages * 16384 :=
  ⟨h.pageLimit, Nat.le_trans (Nat.add_le_add_left (width c) b.dest) h.destRoom⟩

theorem staged (h : b.Ready s c pages mem rs) (a : Plugin.Prepared c.first) :
    Staged (a.plan.atSite (b.place s) pages) mem (rs.take c.cut) := by
  intro r hr
  change r < a.plan.readers at hr
  rw [a.readers] at hr
  rw [show readAt (rs.take c.cut) r = readAt rs r by simp [readAt,List.getElem?_take_of_lt hr]]
  cases r with
  | zero => exact h.head
  | succ r => exact (h.tail r (Nat.lt_of_lt_of_le hr (cutBound c))).2.2.2

theorem separate (h : b.Ready s c pages mem rs) (a : Plugin.Prepared c.first) :
    Separate (a.plan.atSite (b.place s) pages) (rs.take c.cut)
      (c.first.provider.width c.limit) := by
  apply Separate.mono _ (width c)
  intro r hr
  change r < a.plan.readers at hr
  rw [a.readers] at hr
  rw [show readAt (rs.take c.cut) r = readAt rs r by simp [readAt,List.getElem?_take_of_lt hr]]
  cases r with
  | zero => exact ⟨h.headRoom,h.clear⟩
  | succ r =>
    obtain ⟨len,below,_,_⟩ := h.tail r (Nat.lt_of_lt_of_le hr (cutBound c))
    have endAt := Nat.le_trans (Nat.add_le_add_left len _) below
    exact ⟨Nat.le_trans endAt (Nat.le_trans (Nat.le_add_right ..) h.destRoom),.inl endAt⟩

/-- The current result becomes reader zero. The remaining readers stay at
their original addresses as the slots advance and the destinations swap. -/
theorem next {e : Entry} {t : Pipeline} (h : b.Ready s (.more e t) pages mem rs)
    (mid : Nat) (a : Plugin.Prepared e) {xs : List Word} {mem' : Words}
    (width : xs.length ≤ e.provider.width e.limit)
    (out : Contains mem' b.dest xs) (fixed : ∀ i, i < b.dest → mem' i = mem i) :
    b.next.Ready (s.next mid a.plan) t pages mem' (xs :: rs.drop e.provider.readers.length) := by
  have room := h.destRoom
  have apart := h.apart
  have pos := e.positive
  simp only [lanes] at room apart
  refine ⟨?_,h.pageLimit,h.spareAddr,h.destAddr,h.spareRoom,?_,?_,out,?_,?_,?_⟩
  · rw [List.length_cons,List.length_drop,h.count,readers]
    have := t.readers_pos
    omega
  · change b.dest + t.lanes.2 ≤ pages * 16384
    omega
  · change b.spare + t.lanes.1 ≤ b.dest ∨ b.dest + t.lanes.2 ≤ b.spare
    omega
  · change b.dest + xs.length ≤ pages * 16384
    omega
  · change b.dest + xs.length ≤ b.spare ∨ b.spare + t.lanes.1 ≤ b.dest
    omega
  · intro r hr
    have index : e.provider.readers.length-1+r+1 = e.provider.readers.length+r := by omega
    have ok : e.provider.readers.length-1+r+1 < (more e t).readers := by
      rw [readers]
      omega
    have tail := h.tail _ ok
    rw [index] at tail
    obtain ⟨len,below,spare,contains⟩ := tail
    simp only [Slots.next,Buffers.next,a.readers,Nat.add_assoc]
    rw [show readAt (xs :: rs.drop e.provider.readers.length) (r+1) =
      readAt rs (e.provider.readers.length+r) by simp [readAt,List.getElem?_drop]]
    refine ⟨len,spare,below,?_⟩
    intro i v hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    exact (fixed _ (by omega)).trans (contains i v hit)

end Buffers.Ready
end Lorenz.Plugin.Pipeline
