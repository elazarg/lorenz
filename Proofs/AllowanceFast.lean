import Proofs.Allowance
import Proofs.AllowanceFastBytes

/-! A replacement that costs less can accept a previously denied request.
At every grant accepted by the original, the two guest receipts agree,
including rejected inputs and interrupted callbacks. -/
namespace Lorenz.Library.Allowance.Fast
open Plugin Scalar

theorem price (n : Nat) (control : Word) :
    pipeline.quote [n] [control] = ⟨n * (13*n + 48) + 41 + 4 * min 256 (2*n / 3), 5*n, 1⟩ := by
  obtain ⟨_,reads,_,_,_,_,_,front⟩ := signature
  exact price_of_rate pricedFirst 13 (by decide) reads front (fun _ => rfl) n control (prices n)

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ n * (13*n + 48) + 41 + 4 * min 256 (2*n / 3) ≤ b.steps ∧
    5*n ≤ b.cells ∧ 1 ≤ b.frames

theorem admitted (n : Nat) (control : Word) (b : Budget) :
    pipeline.admitted [n] [control] b = true ↔ Funded n b := by
  obtain ⟨_,_,_,limit,caps,_⟩ := signature
  rw [Pipeline.admitted_iff,price,limit,caps]
  simp [Within,span,Funded]

theorem saving (n : Nat) (control : Word) :
    (pipeline.quote [n] [control]).steps + 8*n*n =
      (Allowance.pipeline.quote [n] [control]).steps := by
  rw [price,Allowance.price]
  simp only [Nat.mul_add, Nat.mul_left_comm n 13 n, Nat.mul_left_comm n 21 n,
    Nat.mul_assoc]
  omega

theorem preserves {n : Nat} {b : Budget} (h : Allowance.Funded n b) : Funded n b :=
  (admitted n 0 b).mp
    ((Pipeline.covers_sound compatible).2.2 [n] [0] b ((Allowance.admitted n 0 b).mpr h))

def decision (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) : Lookup.Receipt :=
  if Funded batch.length b then model batch control calls lookup host else Lookup.denied

theorem outcome (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) :
    Lookup.run spec {} pipeline [batch] [control] b calls lookup host =
      decision batch control b calls lookup host := by
  obtain ⟨provider,reads,params,_⟩ := signature
  have action : Lookup.action spec {} pipeline [batch] [control] calls lookup host =
      model batch control calls lookup host :=
    action_of_group pricedFirst _ _ _ _ _ reads params (group_offer _ provider _ _)
  simp only [Lookup.run,sizes,List.map_cons,List.map_nil,admitted,action,decision]

section
variable (batch : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (lookup : Lookup.Host) (host : Delivery.Host)

def invoke := (Lookup.invoke spec {} plan bytes mem [BitVec.ofNat 32 batch.length]
  steps cells frames calls [control] lookup host).1

/-- Execute the selected byte image, with and without the memory watch. -/
theorem execute (len : batch.length < 2^32)
    (loaded : Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch) :
    let r := decision batch control (allowance steps cells frames) calls.toNat lookup host
    let fee := Lookup.complete (Lookup.tally spec lookup plan [batch] [control]
      steps cells frames calls) r
    let go := fun w => Lookup.invoke spec {} plan bytes mem [BitVec.ofNat 32 batch.length]
      steps cells frames calls [control] lookup host w
    let guard := Lookup.watch spec lookup calls pipeline plan [batch] [control]
    go [] = (some r,fee) ∧ go guard = (some r,fee) ∧ fee.Le cap.toCost ∧
      r.spent ≤ calls.toNat ∧ r.spent ≤ 257 := by
  obtain ⟨_,_,_,_,_,count,arity,_⟩ := signature
  have h := Lookup.deployed certificate [batch] [control] steps cells frames calls
    (by simpa [span,sizes]) count.symm arity.symm mem lookup host
    (fun gate => staged certificate batch mem count (loaded ((admitted ..).mp gate)))
    [control] (Or.inr rfl)
  simp only [sizes,List.map_cons,List.map_nil,outcome,bill] at h
  obtain ⟨plain,watched,fee,ceiling,quota,limit⟩ := h
  exact ⟨plain,watched,fee.trans ceiling,quota,limit⟩

theorem receipt (len : batch.length < 2^32)
    (loaded : Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch) :
    invoke batch control steps cells frames calls mem lookup host =
      some (decision batch control (allowance steps cells frames) calls.toNat lookup host) :=
  congrArg Prod.fst (execute batch control steps cells frames calls mem lookup host len loaded).1

/-- Keep every funded request, even at the cheaper grant chosen for
the new provider. The two memories can have different unused tails. -/
theorem replacement (oldMemory : Memory.Words) (fuel : Word)
    (before : Allowance.Funded batch.length (allowance steps cells frames))
    (after : Funded batch.length (allowance fuel cells frames))
    (old : Memory.Contains oldMemory 0 batch) (new : Memory.Contains mem 0 batch) :
    invoke batch control fuel cells frames calls mem lookup host =
      Allowance.invoke batch control steps cells frames calls oldMemory lookup host := by
  have len : batch.length < 2^32 := Nat.lt_of_le_of_lt before.1 (by decide)
  rw [receipt _ _ _ _ _ _ _ _ _ len (fun _ => new),
    Allowance.receipt _ _ _ _ _ _ _ _ _ len (fun _ => old)]
  rw [decision,Allowance.decision,ite_eq_left after,ite_eq_left before]

end

end Lorenz.Library.Allowance.Fast
