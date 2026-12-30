import Lorenz.Plugin.Lookup.Protocol
import Lorenz.Plugin.Memory

/-!
# In-place record lookup

The guest checks the full shape before entering the loop. Each funded
iteration reads one key and stores a successful reply in the same record.
The cursor is an i32 word index. Only the memory instruction adds the
static byte offset of the buffer.
-/
namespace Lorenz.Plugin.Lookup
open Wasm (Word)
open Memory (Words Contains)

/-- Shift the relative field index in i32, add the byte offset, then
identify the aligned cell in the flat word memory. -/
def cell (base : Nat) (cursor : Word) (field : Nat) : Nat :=
  Memory.byteAddress base (cursor + BitVec.ofNat 32 field) / 4

private def loop (s : Spec) (host : Host) (base : Nat) (limit : Word)
    (calls : Nat) (cursor : Word) (mem : Words) : Scan Words :=
  if cursor = limit then ⟨[],.done mem⟩ else
  match calls with
  | 0 => ⟨[],.stop .exhausted⟩
  | c+1 =>
    let key := mem (cell base cursor s.key)
    match host key with
    | .missing => ⟨[⟨key,.missing⟩],.stop .missing⟩
    | .abort => ⟨[⟨key,.abort⟩],.stop .abort⟩
    | .found v =>
      let next := cursor + BitVec.ofNat 32 s.stride
      let changed := Wasm.store mem (cell base cursor s.slot) v
      (loop s host base limit c next changed).record ⟨key,.found v⟩

def visit (s : Spec) (host : Host) (base n calls : Nat) (mem : Words) : Scan Words :=
  if s.valid n then loop s host base (BitVec.ofNat 32 n) calls 0 mem
  else ⟨[],.stop .malformed⟩

/-- Every field access uses an aligned, nonwrapping four-byte span
inside the original buffer. The static offset is representable too. -/
structure Field (base n i f : Nat) : Prop where
  add : (BitVec.ofNat 32 i + BitVec.ofNat 32 f).toNat = i + f
  offset : 4 * base < 2^32
  exactBytes : Memory.byteAddress base (BitVec.ofNat 32 i + BitVec.ofNat 32 f) =
    4 * (base + i + f)
  aligned : Memory.byteAddress base (BitVec.ofNat 32 i + BitVec.ofNat 32 f) % 4 = 0
  range : let a := Memory.byteAddress base (BitVec.ofNat 32 i + BitVec.ofNat 32 f)
          4 * base ≤ a ∧ a + 4 ≤ 4 * (base+n)
  lastByte : Memory.byteAddress base (BitVec.ofNat 32 i + BitVec.ofNat 32 f) + 3 < 2^32
  word : cell base (BitVec.ofNat 32 i) f = base + i + f

theorem field_exact {base n i f : Nat} (fits : base+n ≤ 2^30) (live : i+f < n) :
    Field base n i f := by
  have add : (BitVec.ofNat 32 i + BitVec.ofNat 32 f).toNat = i + f := by
    rw [BitVec.ofNat_add_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have safe := Memory.address_exact (pages := 65536) (base := base)
    (i := BitVec.ofNat 32 i + BitVec.ofNat 32 f) (by decide) (by omega)
  have addr := safe.exactBytes
  rw [add,← Nat.add_assoc] at addr
  refine ⟨add,safe.offset,addr,?_,?_,safe.lastByte,?_⟩
  · rw [addr,Nat.mul_mod_right]
  · dsimp only
    omega
  · rw [cell,addr,Nat.mul_div_cancel_left _ (by decide)]

/-- The guest load or store also succeeds at the deployed page bound. -/
theorem Field.index {base n i f pages : Nat} (h : Field base n i f)
    (room : base+n ≤ pages * 16384) :
    Memory.index pages base (BitVec.ofNat 32 i + BitVec.ofNat 32 f) = some (base+i+f) := by
  have := h.range.2
  rw [Memory.index,ite_eq_left (by omega)]
  exact congrArg some h.word

/-- A complete row supports both the key load and the conditional store.
The next cursor may equal the end, but can never wrap back to zero. -/
structure Row (s : Spec) (base n i : Nat) : Prop where
  active : BitVec.ofNat 32 i ≠ BitVec.ofNat 32 n
  load : Field base n i s.key
  save : Field base n i s.slot
  advance : (BitVec.ofNat 32 i + BitVec.ofNat 32 s.stride).toNat = i + s.stride

theorem row_exact (s : Spec) {base n i : Nat} (fits : base+n ≤ 2^30)
    (room : i + s.stride ≤ n) : Row s base n i := by
  have := s.read
  have := s.write
  refine ⟨?_,field_exact fits (by omega),field_exact fits (by omega),?_⟩
  · intro eq
    have bad := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^32),
      Nat.mod_eq_of_lt (by omega : n < 2^32)] at bad
    omega
  · rw [BitVec.ofNat_add_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- Exactly the complete records are active. Advancing past the final
one reaches the input length itself, including for an empty buffer. -/
theorem cursor_exact (s : Spec) {base n : Nat} (valid : s.valid n) (fits : base+n ≤ 2^30) :
    (∀ r, r < n / s.stride → Row s base n (r * s.stride)) ∧
    (BitVec.ofNat 32 (n / s.stride * s.stride)).toNat = n := by
  have last := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid.1)
  constructor
  · intro r hr
    apply row_exact s fits
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hr) (Nat.le_of_eq last)
  · rw [last,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem loaded_tail {mem : Words} {base : Nat} {xs : List Word}
    (s : Spec) (loaded : Contains mem base xs) (v : Word) :
    Contains (Wasm.store mem (base + s.slot) v) (base + s.stride) (xs.drop s.stride) := by
  intro j w hit
  rw [List.getElem?_drop] at hit
  have := s.write
  rw [Wasm.store,ite_eq_right (by omega),Nat.add_assoc]
  exact loaded _ _ hit

private theorem join {before after : Words} {base : Nat} {row ys : List Word}
    (head : Contains before base row) (tail : Contains after (base + row.length) ys)
    (kept : ∀ j, j < base + row.length → after j = before j) :
    Contains after base (row ++ ys) := by
  intro j w hit
  by_cases h : j < row.length
  · rw [List.getElem?_append_left h] at hit
    exact (kept _ (by omega)).trans (head _ _ hit)
  · rw [List.getElem?_append_right (by omega)] at hit
    rw [show base + j = base + row.length + (j - row.length) by omega]
    exact tail _ _ hit

private def Matches (mem : Words) (base n : Nat) (run : Scan Words)
    (model : Scan (List Word)) : Prop :=
  run.queries = model.queries ∧
  match model.result with
  | .stop why => run.result = .stop why
  | .done ys => ∃ out, run.result = .done out ∧ Contains out base ys ∧
      ∀ j, j < base ∨ base + n ≤ j → out j = mem j

private theorem found (s : Spec) {mem : Words} {base : Nat} {xs : List Word}
    {run : Scan Words} {model : Scan (List Word)}
    (loaded : Contains mem base xs) (room : s.stride ≤ xs.length) (key v : Word)
    (tail : Matches (Wasm.store mem (base + s.slot) v) (base+s.stride)
      (xs.drop s.stride).length run model) :
    Matches mem base xs.length (run.record ⟨key,.found v⟩)
      ((model.prepend ((xs.take s.stride).set s.slot v)).record ⟨key,.found v⟩) := by
  obtain ⟨queries,result⟩ := tail
  unfold Matches Scan.record Scan.prepend
  cases h : model.result with
  | stop why =>
    rw [h] at result
    exact ⟨congrArg _ queries,result⟩
  | done ys =>
    rw [h] at result
    obtain ⟨out,done,rest,kept⟩ := result
    have size := List.length_take_of_le room
    have slot := s.write
    have head := (loaded.prefix (List.take_prefix s.stride xs)).set
      (i := s.slot) (by omega) v
    refine ⟨congrArg _ queries,out,done,join head ?_ ?_,?_⟩
    · rw [List.length_set,size]
      exact rest
    · rw [List.length_set,size]
      exact fun j lt => kept j (.inl lt)
    · intro j outside
      rw [List.length_drop] at kept
      rw [kept j (by omega),Wasm.store,ite_eq_right (by omega)]

private theorem loop_rows (s : Spec) (host : Host) (base n : Nat) (fits : base+n ≤ 2^30)
    (count i calls : Nat) (xs : List Word) (mem : Words)
    (loaded : Contains mem (base+i) xs) (size : xs.length = count * s.stride)
    (remaining : i + xs.length = n) :
    Matches mem (base+i) xs.length
      (loop s host base (BitVec.ofNat 32 n) calls (BitVec.ofNat 32 i) mem)
      (rows s host count xs calls) := by
  induction count generalizing i calls xs mem with
  | zero =>
    rw [Nat.zero_mul] at size
    rw [loop.eq_def,ite_eq_left (by rw [show i = n by omega]),rows]
    exact ⟨rfl,mem,rfl,by simp [Contains],fun _ _ => rfl⟩
  | succ count ih =>
    rw [Nat.succ_mul] at size
    have room : s.stride ≤ xs.length := by omega
    have ok := row_exact s (i := i) fits (by omega)
    rw [loop.eq_def,ite_eq_right ok.active]
    cases calls with
    | zero =>
      rw [rows]
      exact ⟨rfl,rfl⟩
    | succ calls =>
      have live := Nat.lt_of_lt_of_le s.read room
      have read : mem (base + i + s.key) = xs[s.key]?.getD 0 := by
        rw [List.getElem?_eq_getElem live]
        exact loaded _ _ (List.getElem?_eq_getElem live)
      rw [rows]
      simp only [ok.load.word,ok.save.word,read]
      cases reply : host (xs[s.key]?.getD 0) with
      | missing | abort => exact ⟨rfl,rfl⟩
      | found v =>
        apply found s loaded room _ v
        rw [BitVec.ofNat_add_ofNat,Nat.add_assoc base i s.stride]
        exact ih (i+s.stride) calls _ _ (by
          rw [← Nat.add_assoc base i s.stride]
          exact loaded_tail s loaded v)
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

variable (s : Spec) (host : Host) (calls : Nat) {mem : Words} {base : Nat} {xs : List Word}
    (loaded : Contains mem base xs) (fits : base + xs.length ≤ 2^30)
include loaded fits

private theorem visit_ok :
    Matches mem base xs.length (visit s host base xs.length calls mem) (fill s host xs calls) := by
  unfold visit fill
  by_cases valid : s.valid xs.length
  · rw [ite_eq_left valid,ite_eq_left valid]
    exact loop_rows s host base xs.length fits _ 0 calls xs mem loaded
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid.1)).symm (Nat.zero_add _)
  · rw [ite_eq_right valid,ite_eq_right valid]
    exact ⟨rfl,rfl⟩

/-- The in-place execution observes the same keys and replies in order,
even when it stops early or overwrites its own key field. -/
theorem visit_queries :
    (visit s host base xs.length calls mem).queries = (fill s host xs calls).queries :=
  (visit_ok s host calls loaded fits).1

theorem visit_stop {why : Stop} (h : (fill s host xs calls).result = .stop why) :
    (visit s host base xs.length calls mem).result = .stop why := by
  have result := (visit_ok s host calls loaded fits).2
  rwa [h] at result

/-- Only cells of the original payload may differ after success. -/
theorem visit_done {ys : List Word} (h : (fill s host xs calls).result = .done ys) :
    ∃ out, (visit s host base xs.length calls mem).result = .done out ∧
      Contains out base ys ∧ ∀ j, j < base ∨ base + xs.length ≤ j → out j = mem j := by
  have result := (visit_ok s host calls loaded fits).2
  rwa [h] at result

end Lorenz.Plugin.Lookup
