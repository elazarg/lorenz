import Lorenz.Plugin.Packed.Deployment

/-!
# Dense byte readers with a little-endian word output

The linear memory has one byte per reserved input element, up to three
alignment bytes and four bytes per scratch element. The logical machine
uses element indices throughout. Its watch excludes gaps between
initialized prefixes, alignment padding and unused page tails.
-/
namespace Lorenz.Plugin.Mixed
open Wasm (Word)

theorem padding (p : Plan) :
    p.scratch ≤ Packing.byteInput.scratch p ∧ Packing.byteInput.scratch p < p.scratch + 4 := by
  simp only [Packing.scratch]
  omega

theorem aligned (p : Plan) : Packing.byteInput.scratch p % 4 = 0 := by
  simp [Packing.scratch]

theorem offset_exact (p : Plan) (small : p.scratch < 2^30) :
    (BitVec.ofNat 32 (Packing.byteInput.scratch p)).toNat = Packing.byteInput.scratch p := by
  have := padding p
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- The empty reservation also exports a page. -/
theorem pages_bounds (p : Plan) :
    Packing.byteInput.scratch p + 4 * p.capacity ≤ Packing.byteInput.pages p * 65536 ∧
    Packing.byteInput.pages p * 65536 ≤ Packing.byteInput.scratch p + 4 * p.capacity + 65536 := by
  simp only [Packing.pages]
  omega

theorem pages_le (p : Plan) (positive : 0 < p.pages)
    (room : p.scratch + p.capacity ≤ p.pages * 16384) :
    Packing.byteInput.pages p ≤ p.pages := by
  simp only [Packing.pages,Packing.scratch]
  omega

theorem pages_valid (p : Plan) (ok : p.pages ≤ 65536)
    (room : p.scratch + p.capacity ≤ p.pages * 16384) :
    0 < Packing.byteInput.pages p ∧ Packing.byteInput.pages p ≤ 65536 := by
  simp only [Packing.pages,Packing.scratch]
  omega

def load32 (mem : Packed.Bytes) (a : Nat) : Word :=
  BitVec.ofNat 32 ((mem a).toNat + 256 * (mem (a+1)).toNat +
    65536 * (mem (a+2)).toNat + 16777216 * (mem (a+3)).toNat)

private def octet (v : Word) (k : Nat) : UInt8 := UInt8.ofNat (v.toNat / 256^k)

private theorem octet_load32 (mem : Packed.Bytes) (a k : Nat) (hk : k < 4) :
    octet (load32 mem a) k = mem (a+k) := by
  have := (mem a).toNat_lt
  have := (mem (a+1)).toNat_lt
  have := (mem (a+2)).toNat_lt
  have := (mem (a+3)).toNat_lt
  apply UInt8.toNat_inj.mp
  rw [octet,load32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),UInt8.toNat_ofNat']
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero,Nat.pow_zero,Nat.div_one]
    omega
  all_goals omega

private theorem load32_octets {mem : Packed.Bytes} {a : Nat} {v : Word}
    (bytes : ∀ k, k < 4 → mem (a+k) = octet v k) : load32 mem a = v := by
  apply BitVec.eq_of_toNat_eq
  have first := bytes 0 (by decide)
  rw [Nat.add_zero] at first
  rw [load32,BitVec.toNat_ofNat,first,bytes 1 (by decide),
    bytes 2 (by decide),bytes 3 (by decide)]
  have := v.isLt
  simp only [octet,UInt8.toNat_ofNat']
  omega

def store32 (mem : Packed.Bytes) (a : Nat) (v : Word) : Packed.Bytes :=
  fun j => if a ≤ j ∧ j < a+4 then octet v (j-a) else mem j

theorem load32_store32 (mem : Packed.Bytes) (a : Nat) (v : Word) :
    load32 (store32 mem a v) a = v := by
  apply load32_octets
  intro k hk
  rw [store32,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem store32_outside (mem : Packed.Bytes) (a : Nat) (v : Word) {j : Nat}
    (outside : j < a ∨ a+4 ≤ j) : store32 mem a v j = mem j :=
  ite_eq_right (by omega)

/-- The logical split precedes padding. The byte loads on the left and
the word loads on the right never interpret the padding as an element. -/
def expand (p : Plan) (mem : Packed.Bytes) : Memory.Words :=
  fun i => if i < p.scratch then Packed.expand mem i
    else load32 mem (Packing.byteInput.scratch p + 4 * (i-p.scratch))

theorem expand_input (p : Plan) (mem : Packed.Bytes) {i : Nat} (h : i < p.scratch) :
    expand p mem i = Packed.expand mem i := ite_eq_left h

theorem expand_scratch (p : Plan) (mem : Packed.Bytes) (i : Nat) :
    expand p mem (p.scratch + i) = load32 mem (Packing.byteInput.scratch p + 4 * i) := by
  rw [expand,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem staged_iff {p : Plan} {rs : Stream.Readers} (mem : Packed.Bytes)
    (dense : p.placement = .dense) (count : rs.length = p.readers)
    (size : Within (sizes rs) p.limit p.caps) :
    Memory.Staged p (expand p mem) rs ↔ Memory.Staged p (Packed.expand mem) rs := by
  have same (r : Nat) (valid : r < p.readers) (i : Nat) (v : Word)
      (hit : (Stream.readAt rs r)[i]? = some v) :
      expand p mem (p.base r + i) = Packed.expand mem (p.base r + i) := by
    have := Memory.dense_end dense count size valid
    have := (List.getElem?_eq_some_iff.mp hit).choose
    exact expand_input p mem (by omega)
  exact ⟨fun h r hr i v hit => (same r hr i v hit).symm.trans (h r hr i v hit),
    fun h r hr i v hit => (same r hr i v hit).trans (h r hr i v hit)⟩

/-- Materialize the final scratch words in the host's byte memory.
Reader gaps, alignment bytes and unused pages retain their old contents. -/
def commit (p : Plan) (old : Packed.Bytes) (words : Memory.Words) : Packed.Bytes :=
  fun a =>
    let start := Packing.byteInput.scratch p
    let off := a - start
    if start ≤ a ∧ a < start + 4 * p.capacity then
      octet (words (p.scratch + off / 4)) (off % 4)
    else old a

theorem commit_outside (p : Plan) (old : Packed.Bytes) (words : Memory.Words) {i : Nat}
    (outside : i < Packing.byteInput.scratch p ∨ Packing.byteInput.scratch p + 4*p.capacity ≤ i) :
    commit p old words i = old i := by
  simp only [commit]
  exact ite_eq_right (by omega)

theorem commit_stable (p : Plan) (old : Packed.Bytes) (words : Memory.Words) {high : Nat}
    (unchanged : ∀ j, p.scratch + high ≤ j → words j = expand p old j) {i : Nat}
    (outside : i < Packing.byteInput.scratch p ∨ Packing.byteInput.scratch p + 4*high ≤ i) :
    commit p old words i = old i := by
  simp only [commit]
  split
  · rw [unchanged _ (by omega),expand_scratch,octet_load32 _ _ _ (by omega)]
    congr 1
    omega
  · rfl

theorem load32_commit (p : Plan) (old : Packed.Bytes) (words : Memory.Words)
    {i : Nat} (hi : i < p.capacity) :
    load32 (commit p old words) (Packing.byteInput.scratch p + 4 * i) = words (p.scratch + i) := by
  apply load32_octets
  intro k hk
  simp only [commit]
  rw [ite_eq_left (by omega)]
  congr 1
  · congr 2
    omega
  · omega

def slice (mem : Packed.Bytes) (offset count : Nat) : List Word :=
  (List.range count).map fun i => load32 mem (offset + 4 * i)

theorem slice_commit (p : Plan) (old : Packed.Bytes) (words : Memory.Words)
    {n : Nat} (fits : n ≤ p.capacity) :
    slice (commit p old words) (Packing.byteInput.scratch p) n = Memory.slice words p.scratch n :=
  List.map_congr_left fun _ hi => load32_commit p old words (Nat.lt_of_lt_of_le (List.mem_range.mp hi) fits)

/-- Decode the aligned byte pointer relative to the logical scratch
region. Both layouts pass the number of words to the host. -/
def finish (p : Plan) (m : Memory.Machine) (host : List Word → Bool) : Outcome :=
  if m.env p.result = 0 then ⟨1,none⟩
  else if (m.env 4).toNat = 0 then ⟨2,none⟩
  else
    let ptr := BitVec.ofNat 32 (Packing.byteInput.scratch p)
    let base := p.scratch + (ptr.toNat - Packing.byteInput.scratch p) / 4
    let payload := Memory.slice m.mem base (m.env p.slots).toNat
    ⟨if host payload then 4 else 3,some payload⟩

theorem finish_eq (p : Plan) (m : Memory.Machine) (host : List Word → Bool)
    (small : p.scratch < 2^30) : Memory.finish p m host = finish p m host := by
  simp only [Memory.finish,finish,offset_exact p small,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * p.scratch < 2^32),
    Nat.mul_div_cancel_left _ (by decide : 0 < 4),Nat.sub_self,Nat.zero_div,Nat.add_zero]

def readerAddress (p : Plan) (r : Nat) (i : Word) : Nat :=
  p.base r + (i &&& 1073741823).toNat

def scratchAddress (p : Plan) (i : Word) : Nat :=
  Packing.byteInput.scratch p + (i <<< 2).toNat

/-- A successful logical access identifies an element. Its physical
address must be in the right region and cover every byte of the value. -/
structure Reader (p : Plan) (r : Nat) (i : Word) (j : Nat) : Prop where
  index : Memory.index p.pages (p.base r) i = some j
  byte : readerAddress p r i = j
  input : j < p.scratch
  before : j < Packing.byteInput.scratch p
  capacity : j < Packing.byteInput.pages p * 65536
  lastByte : j < 2^32

structure Scratch (p : Plan) (i : Word) (j : Nat) : Prop where
  index : Memory.index p.pages p.scratch i = some j
  word : p.scratch ≤ j ∧ j < p.scratch + p.capacity
  bytes : scratchAddress p i = Packing.byteInput.scratch p + 4 * (j-p.scratch)
  aligned : scratchAddress p i % 4 = 0
  capacity : scratchAddress p i + 4 ≤ Packing.byteInput.pages p * 65536
  lastByte : scratchAddress p i + 3 < 2^32

structure Layout (p : Plan) (ns : List Nat) (high : Nat) : Prop where
  pages : p.pages ≤ 65536
  room : p.scratch + p.capacity ≤ p.pages * 16384
  inputs : ∀ r, r < p.readers → p.base r + ns[r]?.getD 0 ≤ p.scratch
  used : high ≤ p.capacity

theorem layout {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (count : rs.length = e.provider.readers.length) (size : Within (sizes rs) e.limit e.caps) :
    Layout c.plan (sizes rs) (e.provider.pass rs args).1.sink.high := by
  refine ⟨c.memory.2.1,by rw [c.capacity]; exact c.memory.2.2,?_,?_⟩
  · intro r hr
    rw [c.readers] at hr
    simpa only [Plan.base,Plan.scratch,c.dense,c.limit,c.caps,c.readers,sizes_length,count] using
      Caps.end_le size (i := r) (by rwa [sizes_length,count])
  · rw [c.capacity]
    exact Nat.le_trans (e.pass_priced rs args).2 (Caps.width_le _ size)

variable {p : Plan} {ns : List Nat} {high r j : Nat} {i : Word}

/-- The mask and shift drop the same two bits, even on a wrapping
index. Only accesses inside the logical watch can use this conversion. -/
theorem Layout.reader (h : Layout p ns high)
    (hit : Memory.index p.pages (p.base r) i = some j)
    (watch : (Memory.regions p ns high).load j = true) : Reader p r i j := by
  obtain ⟨s,valid,_,live⟩ := (Memory.regions_load_iff ..).mp watch
  have input := Nat.lt_of_lt_of_le live (h.inputs s valid)
  have before := Nat.lt_of_lt_of_le input (padding p).1
  have a := Packed.address_of_index (p := p) h.pages hit
  have bound := (pages_bounds p).1
  exact ⟨hit,(Nat.add_comm ..).trans a.exactByte,input,before,by omega,a.lastByte⟩

theorem Layout.scratch (h : Layout p ns high)
    (hit : Memory.index p.pages p.scratch i = some j)
    (watch : (Memory.regions p ns high).store j = true) : Scratch p i j := by
  have live : p.scratch ≤ j ∧ j < p.scratch + high := of_decide_eq_true watch
  have offset := (Packed.address_of_index (p := p) h.pages hit).exactByte
  have exactBytes : scratchAddress p i = Packing.byteInput.scratch p + 4 * (j-p.scratch) := by
    rw [scratchAddress,Packed.shift_mask,← offset,Packed.byteAddress,Nat.add_sub_cancel]
  have := h.used
  have := aligned p
  have := (pages_bounds p).1
  have := (pages_valid p h.pages h.room).2
  exact ⟨hit,by omega,exactBytes,by omega,by omega,by omega⟩

theorem Layout.pending (h : Layout p ns high) {mark count : Nat}
    (hit : Memory.index p.pages p.scratch i = some j)
    (watch : (Memory.regions p ns high).pending mark count j = true) : Scratch p i j := by
  have := (Memory.regions_pending_iff ..).mp watch
  exact h.scratch hit (decide_eq_true (by omega))

/-- For a guarded reader index the mask loses no bits. -/
theorem Layout.reader_exact (h : Layout p ns high)
    (valid : r < p.readers) (live : i.toNat < ns[r]?.getD 0) :
    Reader p r i (p.base r + i.toNat) := by
  have := h.inputs r valid
  have := h.room
  exact h.reader (Memory.address_exact h.pages (by omega)).word
    ((Memory.regions_cover p ns high).1 r valid _ live)

theorem Layout.scratch_exact (h : Layout p ns high) (live : i.toNat < high) :
    Scratch p i (p.scratch + i.toNat) := by
  have := h.used
  have := h.room
  exact h.scratch (Memory.address_exact h.pages (by omega)).word
    ((Memory.regions_cover p ns high).2.1 _ live)

theorem Reader.disjoint {v : Word} {k : Nat} (a : Reader p r i j) (b : Scratch p v k) :
    readerAddress p r i < scratchAddress p v := by
  rw [a.byte,b.bytes]
  exact Nat.lt_of_lt_of_le a.before (Nat.le_add_right ..)

theorem Reader.read (a : Reader p r i j) (mem : Packed.Bytes) :
    Packed.expand mem (readerAddress p r i) = expand p mem j := by
  rw [a.byte,expand_input p mem a.input]

theorem Scratch.read (a : Scratch p i j) (mem : Packed.Bytes) :
    load32 mem (scratchAddress p i) = expand p mem j := by
  rw [expand,ite_eq_right (Nat.not_lt.mpr a.word.1),a.bytes]

private theorem load32_outside (mem : Packed.Bytes) (v : Word) (a b : Nat)
    (apart : a + 4 ≤ b ∨ b + 4 ≤ a) : load32 (store32 mem a v) b = load32 mem b := by
  rw [load32,load32,store32_outside _ _ _ (j := b) (by omega),
    store32_outside _ _ _ (j := b+1) (by omega),store32_outside _ _ _ (j := b+2) (by omega),
    store32_outside _ _ _ (j := b+3) (by omega)]

/-- A single four-byte store has exactly the logical word effect, for
both an append and an overwrite of a pending element. -/
theorem Scratch.store (a : Scratch p i j) (mem : Packed.Bytes) (v : Word) :
    expand p (store32 mem (scratchAddress p i) v) = Wasm.store (expand p mem) j v := by
  have := a.word
  have := a.bytes
  have := padding p
  funext k
  rw [Wasm.store]
  by_cases eq : k = j
  · subst k
    rw [ite_eq_left rfl,expand,ite_eq_right (by omega),← a.bytes,load32_store32]
  rw [ite_eq_right eq]
  by_cases input : k < p.scratch
  · rw [expand_input _ _ input,expand_input _ _ input,Packed.expand,Packed.expand,
      store32_outside _ _ _ (by omega)]
  rw [expand,expand,ite_eq_right input,ite_eq_right input]
  exact load32_outside _ _ _ _ (by omega)

theorem commit_expand (p : Plan) (old : Packed.Bytes) : commit p old (expand p old) = old := by
  funext i
  exact commit_stable p old _ (high := 0) (fun _ _ => rfl) (by omega)

/-- Materializing after a logical store gives the same bytes as storing
directly into the previously materialized memory. -/
theorem Scratch.commit_store (a : Scratch p i j) (old : Packed.Bytes)
    (words : Memory.Words) (v : Word) :
    commit p old (Wasm.store words j v) = store32 (commit p old words) (scratchAddress p i) v := by
  have := a.word
  have := a.bytes
  funext k
  by_cases inside : scratchAddress p i ≤ k ∧ k < scratchAddress p i + 4
  · rw [store32,ite_eq_left inside]
    simp only [commit,Wasm.store]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    congr 1
    omega
  rw [store32,ite_eq_right inside]
  simp only [commit,Wasm.store]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

end Lorenz.Plugin.Mixed
