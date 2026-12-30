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

def policy : Policy := by
  have layout := signature.2.2.2
  refine ⟨pipeline,bytes,certificate,cap,bill,layout.2.2.1,layout.2.2.2.1,layout.1,layout.2.1,
    fun n => ⟨n * (13*n + 48) + 41 + 4 * min 256 (2*n / 3),5*n,1⟩,price,?_⟩
  intro xs _ control calls lookup host
  obtain ⟨provider,reads,params,_⟩ := signature
  exact action_of_group pricedFirst _ _ _ _ _ reads params (group_offer _ provider _ _)

theorem admitted (n : Nat) (control : Word) (b : Budget) :
    pipeline.admitted [n] [control] b = true ↔ Funded n b :=
  policy.admitted n control b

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
      decision batch control b calls lookup host :=
  policy.outcome batch control b calls lookup host

section
variable (batch : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (lookup : Lookup.Host) (host : Delivery.Host)

abbrev invoke := policy.invoke

/-- Execute the selected byte image, with and without the memory watch. -/
abbrev execute := policy.execute

theorem receipt (len : batch.length < 2^32)
    (loaded : Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch) :
    invoke batch control steps cells frames calls mem lookup host =
      some (decision batch control (allowance steps cells frames) calls.toNat lookup host) :=
  policy.receipt batch control steps cells frames calls mem lookup host len loaded

/-- Keep every funded request, even at the cheaper grant chosen for
the new provider. The two memories can have different unused tails. -/
theorem replacement (oldMemory : Memory.Words) (fuel : Word)
    (before : Allowance.Funded batch.length (allowance steps cells frames))
    (after : Funded batch.length (allowance fuel cells frames))
    (old : Memory.Contains oldMemory 0 batch) (new : Memory.Contains mem 0 batch) :
    invoke batch control fuel cells frames calls mem lookup host =
      Allowance.invoke batch control steps cells frames calls oldMemory lookup host :=
  Allowance.policy.replacement batch control steps cells frames calls oldMemory lookup host
    policy fuel cells frames mem before after old new

end

end Lorenz.Library.Allowance.Fast
