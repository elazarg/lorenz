import Proofs.VarintBytes
import Lorenz.Plugin.ByteTransfer

/-!
# From a word batch through two compiled guests and back

The host accepts both publications and grants each guest exactly its
published source price, one frame and one credit. It copies the first
payload into the second reader. Neither memory needs to be cleared.
-/
namespace Lorenz.Library.Varint
open Plugin
open Wasm (Word Cost)

private abbrev word (n : Nat) : Word := BitVec.ofNat 32 n

def send (mem : Memory.Words) (n : Nat) : Option Outcome × Cost :=
  Memory.invokeMeter encoder.plan encoderBytes mem [word n]
    (word (70*n + 7)) (word (6*n)) 1 1 [] (fun _ => true)

def receive (mem : Packed.Bytes) (xs : List Word) : Option Outcome × Cost :=
  let n := xs.length
  Mixed.invokeMeter decoder.plan decoderBytes (Packed.stage mem xs) [word n]
    (word (42*n + 13)) (word (2*n)) 1 1 [] (fun _ => true)

private theorem charged {cost limit : Wasm.Bill} (bound : cost.Fits limit) :
    cost.toCost.Le limit.toCost := ⟨bound.1,bound.2.1,bound.2.2.1⟩

theorem sent (ys : List Word) (mem : Memory.Words)
    (room : ys.length ≤ 2730) (loaded : Memory.Contains mem 0 ys) :
    (send mem ys.length).1 = some ⟨4,some (encode ys)⟩ ∧
      (send mem ys.length).2.Le encoderCap.toCost := by
  let n := ys.length
  let b := allowance (word (70*n + 7)) (word (6*n)) 1
  have permit : encoder.entry.admitted [n] b = true := by
    have limit : encoder.entry.limit = 2730 := by kernel_rfl
    have caps : encoder.entry.caps = [] := by kernel_rfl
    rw [Entry.admitted,encode_price,limit,caps]
    simp [Within,span,Caps.allows,b,allowance,word,n,
      Nat.mod_eq_of_lt (by omega : 70 * ys.length + 7 < 2^32),
      Nat.mod_eq_of_lt (by omega : 6 * ys.length < 2^32)]
    omega
  have ran : encoder.entry.run [ys] [] b 1 (fun _ => true) = ⟨4,some (encode ys)⟩ := by
    have answer : encoder.entry.provider.run [ys] [] = (encode ys,1) :=
      writer.symm ▸ Encoder.run ys
    simp only [Entry.run,sizes,List.map_cons,List.map_nil,show ys.length = n from rfl,
      permit,ite_true,answer,settle_eq]
    rfl
  obtain ⟨ok,_,_,bound⟩ := encoder.metered_single ys (word (70*n+7)) (word (6*n)) 1 1
    mem (fun _ => true) (by omega) (by kernel_rfl) (by kernel_rfl) (fun _ => loaded)
  dsimp only at ok
  unfold send
  rw [ok]
  exact ⟨congrArg some ran,charged bound⟩

theorem received (ys : List Word) (mem : Packed.Bytes)
    (room : (encode ys).length ≤ 13104) :
    (receive mem (encode ys)).1 = some ⟨4,some ys⟩ ∧
      (receive mem (encode ys)).2.Le decoderCap.toCost := by
  let n := (encode ys).length
  let b := allowance (word (42*n+13)) (word (2*n)) 1
  have paid : Funded n b := by
    have h : n ≤ 13104 := room
    simp [Funded,b,allowance,word,h,
      Nat.mod_eq_of_lt (by omega : 42*n + 13 < 2^32),
      Nat.mod_eq_of_lt (by omega : 2*n < 2^32)]
  have ran : expected (encode ys) b 1 (fun _ => true) = ⟨4,some ys⟩ := by
    rw [expected,ite_eq_left paid,decode_encode,settle_eq]
    rfl
  obtain ⟨_,ok,bound⟩ := checked (encode ys) (word (42*n+13)) (word (2*n)) 1 1
    (Packed.stage mem (encode ys)) (fun _ => true) (by omega)
    (fun _ => Packed.stage_contains mem _ (encode_bytes ys))
  unfold receive
  dsimp only
  rw [ok]
  exact ⟨congrArg some ran,charged bound⟩

/-- The decoder receives the payload actually offered by the encoder.
For longer batches only the measured encoded length can determine fit. -/
theorem roundtrip (ys : List Word) (mem : Memory.Words) (old : Packed.Bytes)
    (room : ys.length ≤ 2730) (space : (encode ys).length ≤ 13104)
    (loaded : Memory.Contains mem 0 ys) :
    let first := send mem ys.length
    let payload := (first.1.bind Outcome.sent).getD []
    let last := receive old payload
    first.1 = some ⟨4,some (encode ys)⟩ ∧ last.1 = some ⟨4,some ys⟩ ∧
      first.2.Le encoderCap.toCost ∧ last.2.Le decoderCap.toCost := by
  obtain ⟨out,first⟩ := sent ys mem room loaded
  obtain ⟨back,last⟩ := received ys old space
  dsimp only
  rw [out]
  exact ⟨rfl,back,first,last⟩

theorem always_fits {ys : List Word} (room : ys.length ≤ 2620) :
    ys.length ≤ 2730 ∧ (encode ys).length ≤ 13104 := by
  have := (Encoder.length ys).2
  omega

end Lorenz.Library.Varint
