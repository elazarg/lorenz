import Proofs.Allowance
import Proofs.AllowanceSlotsBytes
import Proofs.AllowanceSlotsGroup
import Proofs.AllowanceRowsReport

/-! Both stages use record views. Replacing the two passes changes the
admission price without changing the receipt of a funded request. -/
namespace Lorenz.Library.Allowance.Slots
open Plugin Scalar

def policy : Policy := by
  have layout := signature.2.2.2.2
  refine ⟨pipeline,bytes,certificate,cap,bill,layout.2.2.1,layout.2.2.2.1,layout.1,layout.2.1,
    fun n => ⟨(32*(n/2) + 93)*(n/2) + 37 + 4 * min 256 (n/2),n + 6*(n/2),1⟩,price,?_⟩
  intro xs small control calls lookup host
  obtain ⟨front,back,reads,params,_⟩ := signature
  exact action_of_offers pricedFirst last _ _ _ _ _ reads params
    (group_offer _ front _ _ (by omega)) (fun ys h => Records.report_offer _ (back.trans same_report) _ (by omega))

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ (32*(n/2) + 93)*(n/2) + 37 + 4 * min 256 (n/2) ≤ b.steps ∧
    n + 6*(n/2) ≤ b.cells ∧ 1 ≤ b.frames

theorem admitted (n : Nat) (control : Word) (b : Budget) :
    pipeline.admitted [n] [control] b = true ↔ Funded n b :=
  policy.admitted n control b

theorem preserves {n : Nat} {b : Budget} (h : Allowance.Funded n b) : Funded n b :=
  (admitted n 0 b).mp
    ((Pipeline.covers_sound compatible).2.2 [n] [0] b ((Allowance.admitted n 0 b).mpr h))

abbrev invoke := policy.invoke
abbrev execute := policy.execute

theorem replacement (batch : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (lookup : Lookup.Host) (host : Delivery.Host)
    (prior : Memory.Words) (fuel room : Word)
    (before : Allowance.Funded batch.length (allowance steps cells frames))
    (after : Funded batch.length (allowance fuel room frames))
    (old : Memory.Contains prior 0 batch) (new : Memory.Contains mem 0 batch) :
    invoke batch control fuel room frames calls mem lookup host =
      Allowance.invoke batch control steps cells frames calls prior lookup host :=
  Allowance.policy.replacement batch control steps cells frames calls prior lookup host
    policy fuel room frames mem before after old new

end Lorenz.Library.Allowance.Slots
