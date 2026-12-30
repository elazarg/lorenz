import Proofs.BatchWindowSolver
import Proofs.BatchQuoteSweep

/-! Use both deployed helpers before touching the payload. Reserve the
whole transport grant, and only adjust the logical grant for the owner.
A zero answer from the second helper declines the request. -/
namespace Lorenz.Library.Batch.Window
open Scalar
open WithPolicy (Account)
open Payout.Natural (grouped)

def plan (c : Choice) (b d : Nat) (f s : Word) : Option (Account × Word) := do
  let (a,_) ← Quote.sweep Quote.Fast.bytes Quote.Fast.cap 576 c b d
  let (g,_) ← Wasm.execute bytes (values (args b d f.toNat s.toNat)) cap
  return (a,g)

/-- The query path uses at most 576 + 96 guest instructions. It applies
only to wire lengths that can reach the owner. Larger wires need only
the ordinary decoder quote. The two-frame test stays in the host. -/
theorem complete (c : Choice) (b d : Nat) (f s : Word) (small : b ≤ 2560) (audit : d ≤ 4096) :
    ∃ g, plan c b d f s = some (c.account b d,g) ∧
      g.toNat = choose d (count b d) f.toNat s.toNat := by
  obtain ⟨_,quote,_⟩ := Quote.Fast.complete c b d (by omega) audit
  obtain ⟨g,_,answer,_,eq⟩ := checked b d f.toNat s.toNat small audit f.isLt s.isLt
  exact ⟨g,by rw [plan,quote]; simp only [Bind.bind,Option.bind,answer]; rfl,eq⟩

variable {c : Choice} {r : Request} {m : MemoryState} {s : Word} {a : Account}

/-- The worker receives the returned grant. The caller has checked the
number of frames, the quoted calls and each reached transport stage. -/
theorem respond
    (small : r.input.wire.length ≤ 2560) (audit : r.audit.length ≤ 4096)
    (planned : plan c r.input.wire.length r.audit.length r.owner.steps s =
      some (a,r.owner.cells))
    (active : r.owner.cells.toNat ≠ 0)
    (covered : (WithPolicy.quotes c.provider r (WithPolicy.run c.provider r m)).Covered
      ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩)
    (calls : a.calls ≤ r.input.calls.toNat) (frames : 2 ≤ r.owner.frames.toNat) :
    let x := WithPolicy.run c.provider r m
    (x.spent ≤ a.calls ∧ (BatchMeter.WithPolicy.measure c.provider r m).bill.ops ≤ a.guestOps) ∧
    ((x.reply.bind Prod.snd).isSome ↔
      ∃ report, x.initial.sent = some report ∧ r.audit.length + report.length ≤ 4096) ∧
    (∀ ys, x.sent = some ys ↔ ∃ xs, WithPolicy.Accepted r xs ys ∧
      capacity r.audit.length (grouped xs).length ≤ r.owner.cells.toNat) ∧
    (∀ cells : Word, cells.toNat ≤ s.toNat →
      Safe r.audit.length (count r.input.wire.length r.audit.length) r.owner.steps.toNat cells.toNat →
      ∀ ys, (WithPolicy.run c.provider {r with owner := {r.owner with cells}} m).sent = some ys →
        x.sent = some ys) := by
  obtain ⟨g,done,h⟩ := complete c _ _ r.owner.steps s small audit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans done))
  have paid := Paid.of_chosen c.meter covered calls frames h active
  have bill := WithPolicy.reserved c.meter c.monotone r m (by omega)
  exact ⟨⟨bill.2.1,Nat.le_trans bill.2.2.1 bill.2.2.2.1⟩,offered_iff paid,
    funded_iff paid,fun w le safe _ delivered => dominates paid h w le safe delivered⟩

end Lorenz.Library.Batch.Window
