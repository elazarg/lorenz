import Proofs.TopK
import Proofs.TopKImage

/-! The only readable prefix of the intermediate is the exact number
of real samples passed to the final stage. -/
namespace Lorenz.Library.TopK
open Plugin Scalar Lorenz.Stream

def mask (n : Nat) (p : Word) : Chain.Watch :=
  let m := used n p
  ⟨Memory.regions deployed.plan.first [n] m, Memory.regions deployed.plan.last [m] m⟩

private theorem last_length (ys : List Word) (small : ys.length < 2^32) :
    (chain.last.provider.run [ys] []).1.length = ys.length := by
  rw [descending_run ys small]
  exact (order_spec ys).1.length_eq

theorem watched (xs : List Word) (p : Word) (len : xs.length < 2^32) :
    chain.watch deployed.plan [xs] [p] = mask xs.length p := by
  obtain ⟨_,cut,splitAt,_,_,first,last⟩ := signature
  let middle := (chain.first.provider.run [xs] [p]).1
  have size : middle.length = used xs.length p := middle_length xs p len
  have small : middle.length < 2^32 :=
    by rw [size]; exact Nat.lt_of_le_of_lt (used_le xs.length p).1 len
  have same := last_length middle small
  simp only [Chain.watch,cut,splitAt,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,Func.peak_eq _ _ _ first,Func.peak_eq _ _ _ last,sizes,List.map_cons,List.map_nil,
    mask]
  rw [same,size]

/-- The accessed regions are disjoint even on a reused page. Both
helpers must leave the complete input reservation unchanged. -/
theorem protects_input (n : Nat) (p : Word) (i : Nat) (inside : i < 4096) :
    (mask n p).first.store i = false ∧ (mask n p).last.store i = false ∧
    ∀ mark count, (mask n p).first.pending mark count i = false ∧
      (mask n p).last.pending mark count i = false := by
  obtain ⟨left,_,right⟩ := layout
  have large : i < 8192 := by omega
  simp [mask,Memory.regions,left,right,Nat.not_le_of_lt inside,Nat.not_le_of_lt large]
  intros
  constructor <;> omega

section
variable (xs : List Word) (p steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (loaded : Funded xs.length (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- All control decisions, the actual fee and the prefix watches are
checked against the same submitted guest. -/
theorem execute :
    let fee := deployed.plan.tally [xs] [p] steps cells frames calls
    let result := (decision xs p (allowance steps cells frames)).finish calls.toNat host
    let go := fun w => Chain.invokeMeter deployed.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [p] host w
    let limit := deployed.certificate.boundAt [xs.length]
    go {} = (some result,fee) ∧ go (mask xs.length p) = (some result,fee) ∧
      fee.Le limit ∧ limit.Le cap.toCost := by
  obtain ⟨_,_,_,count,arity,_⟩ := signature
  exact deployed.execute_single xs [p] steps cells frames calls mem host len count arity
    (admitted _ _) (outcome xs p _ _ host) (watched xs p len) loaded

/-- The only possible payload is the first k readings of a descending
sort. A rejection by the publisher still represents a single attempt. -/
theorem offered (ys : List Word) :
    let allowed := Funded xs.length (allowance steps cells frames) ∧
      p.toNat ≤ 512 ∧ 0 < calls.toNat ∧ ys = top xs p.toNat
    let sent := fun w => (deployed.invoke mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [p] host w).bind Outcome.sent
    (sent {} = some ys ↔ allowed) ∧ (sent (mask xs.length p) = some ys ↔ allowed) := by
  obtain ⟨plain,guarded,_⟩ := execute xs p steps cells frames calls mem host len loaded
  simp only [Chain.Replay.invoke,plain,guarded,Option.bind_some,publishes,and_self]

end

end Lorenz.Library.TopK
