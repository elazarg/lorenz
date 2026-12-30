import Proofs.Rgba
import Lorenz.Plugin.Mixed.Replay
import Lorenz.Plugin.Publication
import Lorenz.Proof

/-!
# A one-page RGB24 to RGBA8 deployment

The guest borrows one byte per input channel. Output starts at the next
word boundary after the fixed input region and contains one word per
pixel. Budget denial, incomplete records and a depleted call grant have
different outcomes.
-/
namespace Lorenz.Library.Rgba
open Plugin Scalar Lorenz.Stream

def source : Named.Source := .single (include_str "../examples/plugins/rgba.lor")

def cap : Wasm.Bill := ⟨⟨692853,4,7⟩,15,1,404⟩

def bytes : ByteArray := ⟨#[
  0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00,0x01,0x10,0x02,0x60,0x02,0x7f,0x7f,0x01,
  0x7f,0x60,0x05,0x7f,0x7f,0x7f,0x7f,0x7f,0x01,0x7f,0x02,0x12,0x01,0x06,0x6c,0x6f,
  0x72,0x65,0x6e,0x7a,0x07,0x70,0x75,0x62,0x6c,0x69,0x73,0x68,0x00,0x00,0x03,0x02,
  0x01,0x01,0x05,0x04,0x01,0x01,0x01,0x01,0x07,0x16,0x02,0x09,0x72,0x75,0x6e,0x42,
  0x79,0x74,0x65,0x49,0x6e,0x00,0x01,0x06,0x6d,0x65,0x6d,0x6f,0x72,0x79,0x02,0x00,
  0x0a,0xc1,0x02,0x01,0xbe,0x02,0x01,0x0a,0x7f,0x20,0x00,0x41,0xb6,0xdb,0x01,0x4b,
  0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x01,0x41,0x26,0x20,0x00,0x41,0x03,0x6e,0x6c,
  0x41,0x07,0x6a,0x41,0x09,0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x02,0x20,
  0x00,0x20,0x00,0x41,0x03,0x6e,0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x03,
  0x45,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x00,0x41,0x03,0x70,0x04,0x40,0x41,0x00,
  0x21,0x05,0x05,0x41,0x01,0x21,0x06,0x41,0x00,0x21,0x07,0x20,0x00,0x41,0x03,0x6e,
  0x21,0x0b,0x41,0x92,0xc9,0x00,0x20,0x0b,0x41,0x92,0xc9,0x00,0x20,0x0b,0x49,0x1b,
  0x21,0x0d,0x02,0x40,0x03,0x40,0x20,0x0d,0x45,0x0d,0x01,0x20,0x0d,0x41,0x01,0x6b,
  0x22,0x0d,0x21,0x0b,0x20,0x07,0x22,0x0e,0x20,0x00,0x49,0x04,0x40,0x20,0x0e,0x41,
  0xff,0xff,0xff,0xff,0x03,0x71,0x2d,0x00,0x00,0x21,0x08,0x20,0x07,0x41,0x01,0x6a,
  0x22,0x0e,0x20,0x00,0x49,0x04,0x40,0x20,0x0e,0x41,0xff,0xff,0xff,0xff,0x03,0x71,
  0x2d,0x00,0x00,0x21,0x09,0x20,0x07,0x41,0x02,0x6a,0x22,0x0e,0x20,0x00,0x49,0x04,
  0x40,0x20,0x0e,0x41,0xff,0xff,0xff,0xff,0x03,0x71,0x2d,0x00,0x00,0x21,0x0a,0x20,
  0x08,0x20,0x09,0x72,0x20,0x0a,0x72,0x41,0xff,0x01,0x4b,0x04,0x40,0x41,0x00,0x21,
  0x06,0x0c,0x05,0x05,0x20,0x0c,0x41,0x02,0x74,0x20,0x08,0x20,0x09,0x41,0x08,0x74,
  0x72,0x20,0x0a,0x41,0x10,0x74,0x72,0x41,0x80,0x80,0x80,0x78,0x72,0x36,0x02,0xb8,
  0xdb,0x01,0x20,0x0c,0x41,0x01,0x6a,0x21,0x0c,0x0b,0x05,0x0b,0x05,0x0b,0x05,0x0b,
  0x20,0x07,0x41,0x03,0x6a,0x21,0x07,0x0c,0x00,0x0b,0x0b,0x20,0x06,0x21,0x05,0x0b,
  0x20,0x05,0x45,0x04,0x40,0x41,0x01,0x0f,0x0b,0x20,0x04,0x45,0x04,0x40,0x41,0x02,
  0x0f,0x0b,0x41,0xb8,0xdb,0x01,0x20,0x0c,0x10,0x00,0x04,0x40,0x41,0x04,0x0f,0x0b,
  0x41,0x03,0x0f,0x0b]⟩

def deployed : Replay source bytes cap .byteInput :=
  replayWith .byteInput _ _ _ (by decide +kernel) (by decide +kernel)

private theorem signature :
    deployed.entry.provider.body = body ∧ deployed.entry.provider.readers = ["pixels"] ∧
    deployed.entry.provider.params = [] ∧ deployed.entry.limit = 28086 ∧
    deployed.entry.caps = [] := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem layout :
    deployed.certificate.deployment = cap ∧ deployed.plan.base 0 = 0 ∧
    deployed.plan.scratch = 28086 ∧ Packing.byteInput.scratch deployed.plan = 28088 ∧
    deployed.plan.capacity = 9362 ∧ Packing.byteInput.pages deployed.plan = 1 := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

/-- With separate input and output regions this page fits exactly 9,362
complete pixels. Two bytes are used for alignment at that limit. -/
theorem one_page (k : Nat) : ((3*k + 3) / 4) * 4 + 4*k ≤ 65536 ↔ k ≤ 9362 := by omega

theorem price (n : Nat) : deployed.entry.quote [n] = ⟨38*(n/3) + 16,n + n/3,1⟩ := by
  have quoted : ∀ n, deployed.entry.quote [n] = ⟨max (38*(n/3) + 7) 2 + 9,n + n/3,1⟩ := by
    simp only [Entry.quote_singleton]
    kernel_rfl
  rw [quoted, Nat.max_eq_left (by omega)]

abbrev Funded (n : Nat) (b : Budget) :=
  n ≤ 28086 ∧ 38*(n/3) + 16 ≤ b.steps ∧ n + n/3 ≤ b.cells ∧ 1 ≤ b.frames

theorem admitted (n : Nat) (b : Budget) :
    deployed.entry.admitted [n] b = true ↔ Funded n b := by
  rw [Entry.admitted, price, signature.2.2.2.1, signature.2.2.2.2]
  simp [Funded, Within, span, Caps.allows]

theorem checked (xs : List Word) (small : xs.length < 2^32) :
    deployed.entry.provider.run [xs] [] = decode xs :=
  run _ signature.1 signature.2.1 signature.2.2.1 xs small

/-- At the stream interface a caller may supply arbitrary words. An
out-of-range channel prevents publication even in a full triple. -/
theorem source_sent_iff (xs ys : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) (small : xs.length < 2^32) :
    (deployed.entry.run [xs] [] b calls host).sent = some ys ↔
      Funded xs.length b ∧ Valid xs ∧ 0 < calls ∧ ys = payload xs := by
  rw [Entry.sent_iff, checked _ small, accepted]
  simp only [sizes, List.map_cons, List.map_nil, admitted]
  by_cases ok : Valid xs
  · rw [complete ok]
  · simp [ok]

/-- The source view of the first `n` bytes, with no assumptions on the rest
of linear memory. -/
def input (mem : Packed.Bytes) (n : Nat) := (List.range n).map (Packed.expand mem)

@[simp] theorem input_length (mem : Packed.Bytes) (n : Nat) : (input mem n).length = n := by
  simp [input]

private theorem input_at (mem : Packed.Bytes) {n i : Nat} (less : i < n) :
    (input mem n)[i]? = some (Packed.expand mem i) := by
  rw [input, List.getElem?_map, List.getElem?_range less, Option.map_some]

private theorem source_input (mem : Packed.Bytes) (n : Nat) : Octets (input mem n) := by
  rw [Octets, List.all_eq_true]
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact decide_eq_true (Packed.expanded mem i)

def image (mem : Packed.Bytes) (n : Nat) :=
  if n % 3 = 0 then payload (input mem n) else []

theorem image_length (mem : Packed.Bytes) (n : Nat) :
    (image mem n).length = if n % 3 = 0 then n / 3 else 0 := by
  unfold image
  split <;> simp [payload, Rows.triples_length]

private theorem converted (mem : Packed.Bytes) (n : Nat) (small : n < 2^32) :
    deployed.entry.provider.run [input mem n] [] = (image mem n, flag (n % 3 == 0)) := by
  rw [checked _ (by simpa using small)]
  by_cases shape : n % 3 = 0
  · have valid : Valid (input mem n) := ⟨by simpa, source_input ..⟩
    simp [complete valid, image, shape, flag]
  · simp [decode, image, shape, flag]

private theorem high (mem : Packed.Bytes) (n : Nat) (small : n < 2^32) :
    (deployed.entry.provider.pass [input mem n] []).1.sink.high = (image mem n).length := by
  rw [Func.peak_eq _ _ _ (by rw [signature.1]; rfl), converted mem n small]

def decision (mem : Packed.Bytes) (n : Nat) (b : Budget) : Publication :=
  if Funded n b then
    if n % 3 = 0 then .offer (image mem n) else .invalid
  else .denied

theorem outcome (mem : Packed.Bytes) (n : Nat) (b : Budget) (calls : Nat)
    (host : List Word → Bool) (small : n < 2^32) :
    deployed.entry.run [input mem n] [] b calls host = (decision mem n b).finish calls host := by
  rw [Entry.run_publication]
  simp only [Entry.publication, sizes, List.map_cons, List.map_nil, input_length, admitted, decision,
    Entry.offer, converted mem n small]
  by_cases h : n % 3 = 0 <;> simp [flag, h]

/-- On denial or an incomplete last pixel, even scratch stays unchanged.
A complete funded input fills its region regardless of the host's answer. -/
def Writes (mem post : Packed.Bytes) (n : Nat) (b : Budget) : Prop :=
  if Funded n b ∧ n % 3 = 0 then Mixed.Stored deployed.plan mem post (image mem n) (n/3)
  else post = mem

private theorem writes {mem post : Packed.Bytes} {n : Nat} {b : Budget}
    (small : n < 2^32) (state : Mixed.After deployed.plan deployed.entry [input mem n] [] b mem post) :
    Writes mem post n b := by
  simp only [Mixed.After, sizes, List.map_cons, List.map_nil, input_length, admitted,
    high mem n small, converted mem n small, image_length] at state
  by_cases paid : Funded n b
  · rw [ite_eq_left paid] at state
    by_cases shape : n % 3 = 0
    · rw [Writes, ite_eq_left (And.intro paid shape)]
      rwa [ite_eq_left shape] at state
    · rw [ite_eq_right shape] at state
      rw [Writes, ite_eq_right (by simp [shape])]
      exact funext fun i => state.stable i (by omega)
  · simpa [Writes, paid] using state

theorem sent_iff (mem : Packed.Bytes) (n : Nat) (b : Budget) (calls : Nat)
    (host : List Word → Bool) (ys : List Word) :
    ((decision mem n b).finish calls host).sent = some ys ↔
      Funded n b ∧ n % 3 = 0 ∧ 0 < calls ∧ ys = image mem n := by
  rw [decision]
  by_cases h : Funded n b
  · rw [ite_eq_left h, and_iff_right h]
    by_cases shape : n % 3 = 0 <;> by_cases credit : 0 < calls <;>
      simp [Publication.finish, shape, credit]
    exact eq_comm
  · rw [ite_eq_right h]
    simp [Publication.finish, h]

/-- Every byte memory, i32 input length, grant and host response. The
ordinary guest and the watched guest have the same receipt and cost. -/
theorem execute (mem : Packed.Bytes) (len steps cells frames calls : Word)
    (host : List Word → Bool) :
    let n := len.toNat
    let b := allowance steps cells frames
    let charge := deployed.bill [input mem n] [] steps cells frames calls
    let result := (decision mem n b).finish calls.toNat host
    let agree := fun post a =>
      Mixed.run deployed.plan bytes mem [len] steps cells frames calls [] host a = some ⟨result,post⟩ ∧
      Mixed.invokeMeter deployed.plan bytes mem [len] steps cells frames calls [] host a =
        (some result, charge.toCost)
    ∃ post, agree post {} ∧ agree post (Memory.regions deployed.plan [n] (image mem n).length) ∧
      Writes mem post n b ∧ charge.toCost.Le (deployed.plan.boundAt [n]) ∧ charge.Fits cap ∧
      (deployed.entry.usage [input mem n] [] b calls.toNat).Fits b ∧
      result.remaining calls.toNat + result.spent = calls.toNat := by
  have count : deployed.entry.provider.readers.length = 1 := by rw [signature.2.1]; rfl
  have staged : Memory.Staged deployed.plan (Packed.expand mem) [input mem len.toNat] := by
    intro i hi
    rw [deployed.certificate.readers, count] at hi
    obtain rfl : i = 0 := by omega
    rw [layout.2.1]
    intro j x hit
    change (input mem len.toNat)[j]? = some x at hit
    have less := (List.getElem?_eq_some_iff.mp hit).choose
    rw [input_length] at less
    rw [input_at mem less] at hit
    rw [Nat.zero_add]
    exact Option.some.inj hit
  obtain ⟨post, plain, watch, state, bound, fits, paid, conserved⟩ :=
    deployed.mixed [input mem len.toNat] [] steps cells frames calls mem host
      (by simpa [span, sizes] using len.isLt) count.symm (by rw [signature.2.2.1]; rfl)
      (fun _ => staged)
  simp only [outcome mem len.toNat _ _ _ len.isLt, high mem len.toNat len.isLt, sizes,
    List.map_cons, List.map_nil, input_length, BitVec.ofNat_toNat] at plain watch bound conserved
  exact ⟨post, plain, watch, writes len.isLt state, bound, fits, paid, conserved⟩

/-- A host refusal counts as an attempt to publish. A partial pixel
never spends the call, even if the prefix is a complete image. -/
theorem publishes (mem : Packed.Bytes) (len steps cells frames calls : Word)
    (host : List Word → Bool) (ys : List Word) :
    let n := len.toNat
    let attempted := fun a =>
      (Mixed.invoke deployed.plan bytes mem [len] steps cells frames calls [] host a).bind Outcome.sent
    let permitted := Funded n (allowance steps cells frames) ∧ n % 3 = 0 ∧
      0 < calls.toNat ∧ ys = image mem n
    (attempted {} = some ys ↔ permitted) ∧
      (attempted (Memory.regions deployed.plan [n] (image mem n).length) = some ys ↔ permitted) := by
  obtain ⟨_,plain,watch,_⟩ := execute mem len steps cells frames calls host
  simp only [Mixed.invoke, plain.1, watch.1, Option.map_some, Option.bind_some, sent_iff, and_self]

private theorem pixel_at : ∀ (xs : List Word) (i : Nat), 3*i+2 < xs.length →
    (Rows.triples xs)[i]? = some (xs[3*i]?.getD 0, xs[3*i+1]?.getD 0, xs[3*i+2]?.getD 0)
  | _ :: _ :: _ :: _, 0, _ => rfl
  | r :: g :: b :: xs, i+1, h => by
    simp only [List.length_cons, Nat.mul_succ] at h
    rw [Rows.triples, List.getElem?_cons_succ, Nat.mul_succ]
    exact pixel_at xs i (by omega)
  | [], _, h | [_], _, h | [_,_], _, h => by simp only [List.length_cons, List.length_nil] at h; omega

/-- Each output pixel consists of the original three channels in order
and a final opaque byte. Even the last write is within the page. -/
theorem Writes.pixel {mem post : Packed.Bytes} {n i : Nat} {b : Budget}
    (state : Writes mem post n b) (paid : Funded n b) (shape : n % 3 = 0) (hit : i < n / 3) :
    let a := 28088 + 4*i
    post a = mem (3*i) ∧ post (a+1) = mem (3*i+1) ∧ post (a+2) = mem (3*i+2) ∧
      post (a+3) = 255 ∧ a+4 ≤ 65536 := by
  rw [Writes, ite_eq_left (And.intro paid shape)] at state
  have channel : (image mem n)[i]? = some (pack (Packed.expand mem (3*i),
      Packed.expand mem (3*i+1), Packed.expand mem (3*i+2))) := by
    rw [image, ite_eq_left shape, payload, List.getElem?_map,
      pixel_at _ i (by rw [input_length]; omega),
      input_at mem (by omega), input_at mem (by omega), input_at mem (by omega)]
    rfl
  obtain ⟨word,_,room⟩ := state.word channel
  rw [layout.2.2.2.1] at word
  rw [layout.2.2.2.1, layout.2.2.2.2.2] at room
  intro a
  change Mixed.load32 post a = _ at word
  have eq := congrArg BitVec.toNat word
  simp only [Mixed.load32, pack, Packed.expand, BitVec.toNat_ofNat] at eq
  have := (post a).toNat_lt
  have := (post (a+1)).toNat_lt
  have := (post (a+2)).toNat_lt
  have := (post (a+3)).toNat_lt
  have := (mem (3*i)).toNat_lt
  have := (mem (3*i+1)).toNat_lt
  have := (mem (3*i+2)).toNat_lt
  have alpha : (255 : UInt8).toNat = 255 := rfl
  refine ⟨?_,?_,?_,?_,room⟩ <;> apply UInt8.toNat_inj.mp <;> omega

end Lorenz.Library.Rgba
