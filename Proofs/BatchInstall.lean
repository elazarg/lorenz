import Proofs.BatchTable
import Proofs.BatchRespond

/-!
# Substituting an installed payment policy

`Allowance.Records.installs_table` establishes the rate premise for an
arbitrary checked supplier, and identifies its certificate and all five
columns. Equal rates let the worker keep the Rows source, owner and
credit account. Its guest reservation uses the new operation column.
-/
namespace Lorenz.Library.Batch
open Scalar BatchOperations
open Allowance (Policy)
open Named.Next (Within)

namespace WithPolicy
variable {p q : Policy}

/-- Prices alone suffice *between implementations of the same proved
payment contract*. The replay argument uses only the admission gate. -/
theorem run_eq (rate : p.rate = q.rate) (r : Request) (m : MemoryState) :
    run p r m = run q r m := by
  rw [same_receipt,same_receipt q]
  cases p
  cases q
  dsimp only at rate
  cases rate
  rfl

theorem quotes_eq (rate : p.rate = q.rate) (r : Request) (m : MemoryState) :
    quotes p r (run p r m) = quotes q r (run q r m) := by
  rw [run_eq rate]
  simp only [quotes,p.price,q.price,rate]

end WithPolicy

namespace Installed
open WithPolicy (Account)

/-- Use the existing Rows helper for every field except guest work. -/
def account (p : Policy) (b d : Nat) : Account :=
  {Choice.rows.account b d with guestOps := reserve p.operations b}

/-- This is the signed table adjustment used by the host. The maximum
is taken over the new rows before subtracting the old row. -/
def delta (cost : Nat → Nat) (b : Nat) : Int :=
  if b ≤ 2560 then
    (prefixMax cost (maxDecoded b) : Int) - Allowance.Records.policy.operations (maxDecoded b)
  else 0

theorem adjusted (cost : Nat → Nat) (b d : Nat) (wire : b ≤ 13104) :
    ((Choice.rows.account b d).guestOps : Int) + delta cost b = reserve cost b := by
  have old : Allowance.Records.policy.operations (maxDecoded b) = rowPolicy (maxDecoded b) := by
    simp only [Policy.operations,Allowance.Records.policy,Plugin.Pipeline.Artifact.opsAt,
      Option.map_some,Plugin.Pipeline.charge]
    exact rowPolicy_all_eq (maxDecoded b) (Nat.min_le_left ..)
  have fee : (Choice.rows.account b d).guestOps = Choice.rows.meter.atLength b := by
    unfold Choice.account WithPolicy.forecast
    split <;> rfl
  have formula : Choice.rows.meter.atLength b =
      if b ≤ 2560 then decode b + rowPolicy (maxDecoded b) + BatchOperations.audit (maxReport b)
      else if b ≤ 13104 then decode b else 0 := rfl
  rw [fee,formula,delta,reserve,old,ite_eq_left wire]
  split <;> omega

/-- The deployed eight-field evaluator returns exactly the account
above after adding the signed correction. The helper grant is separate. -/
theorem quoted (p : Policy) (b d : Nat) (wire : b ≤ 13104) (audit : d ≤ 4096) :
    ∃ a left, Quote.sweep Quote.Fast.bytes Quote.Fast.cap 576 .rows b d = some (a,left) ∧
      left ≤ 576 ∧
      {a with guestOps := ((a.guestOps : Int) + delta p.operations b).toNat} = account p b d := by
  obtain ⟨left,done,bound⟩ := Quote.Fast.complete .rows b d wire audit
  refine ⟨_,_,done,bound,?_⟩
  rw [adjusted _ _ _ wire,Int.toNat_natCast]
  rfl

/-- Exact representability on a given integer range needs one check at
the largest wire that can reach the policy, and one decoder-only check. -/
theorem fits_iff (cost : Nat → Nat) (limit : Nat) :
    (∀ b, b ≤ 13104 → reserve cost b ≤ limit) ↔
      reserve cost 2560 ≤ limit ∧ decode 13104 ≤ limit := by
  constructor
  · intro h
    exact ⟨h 2560 (by decide),by simpa [reserve] using h 13104 (Nat.le_refl _)⟩
  rintro ⟨peak,large⟩ b wire
  rw [reserve]
  split
  · next le =>
    rw [reserve,ite_eq_left (Nat.le_refl _)] at peak
    have words : maxDecoded b ≤ maxDecoded 2560 := by unfold maxDecoded; omega
    have report : maxReport b ≤ maxReport 2560 := by unfold maxReport maxGroups; omega
    have middle : prefixMax cost (maxDecoded b) ≤ prefixMax cost (maxDecoded 2560) :=
      (prefixMax_le_iff ..).mpr (fun _ h => le_prefixMax cost (Nat.le_trans h words))
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (decode_mono le) middle)
      (audit_mono report)) peak
  · exact Nat.le_trans (decode_mono wire) large

/-- Validating the individual rows as JavaScript safe integers leaves
one addition to check. At 2,560 bytes the decoder and append ceilings
together use 166,555 operations. -/
theorem safe_iff (cost : Nat → Nat) :
    (∀ b, b ≤ 13104 → reserve cost b ≤ 2^53 - 1) ↔
      prefixMax cost 512 + 166555 ≤ 2^53 - 1 := by
  rw [fits_iff,and_iff_left (show decode 13104 ≤ 2^53 - 1 by decide)]
  rw [reserve,ite_eq_left (Nat.le_refl _),show maxDecoded 2560 = 512 by decide,
    Nat.add_comm (decode 2560),Nat.add_assoc,
    show decode 2560 + BatchOperations.audit (maxReport 2560) = 166555 by decide]

section
variable {p : Policy} (rate : p.rate = Choice.rows.provider.rate)
include rate

/-- The host may stop at any point. The earlier calls and all
attempted guest work still fit the adjusted reservation. -/
theorem reserved (r : Request) (m : MemoryState) (wire : r.input.wire.length ≤ 13104) :
    let a := account p r.input.wire.length r.audit.length
    let x := WithPolicy.run p r m
    let t := BatchMeter.WithPolicy.measure p r m
    let spent := charges p.operations r.input.wire.length x
    Within (WithPolicy.quotes p r x).total a.source ∧ x.spent ≤ a.calls ∧
    t.bill.ops ≤ spent ∧ spent ≤ a.guestOps ∧
    (∀ ys, x.initial.sent = some ys → r.audit.length + ys.length ≤ 4096 →
      CanWrite r.audit.length ys.length a.owner) := by
  obtain ⟨source,calls,_,_,owner⟩ :=
    WithPolicy.reserved Choice.rows.meter Choice.rows.monotone r m wire
  obtain ⟨used,held⟩ := measured p r m wire
  refine ⟨?_,?_,used,held,?_⟩
  · rw [WithPolicy.quotes_eq rate]
    exact source
  · rw [WithPolicy.run_eq rate]
    exact calls
  · rw [WithPolicy.run_eq rate]
    exact owner

/-- The host passes each reached stage its own source quote and the
remaining credits. The logical owner grant funds every report that fits. -/
theorem funded_iff (r : Request) (m : MemoryState) (report : List Word)
    (wire : r.input.wire.length ≤ 13104)
    (covered : (WithPolicy.quotes p r (WithPolicy.run p r m)).Covered
      ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩)
    (calls : (account p r.input.wire.length r.audit.length).calls ≤ r.input.calls.toNat)
    (owner : Within (account p r.input.wire.length r.audit.length).owner r.owner.budget) :
    (WithPolicy.run p r m).sent = some report ↔ ∃ xs, WithPolicy.Accepted r xs report := by
  rw [WithPolicy.run_eq rate]
  rw [WithPolicy.quotes_eq rate] at covered
  exact WithPolicy.funded_iff Choice.rows.meter r m report wire ⟨covered,calls,owner⟩

/-- The partial-grant worker uses the same owner solver. Its existing
offer, delivery and maximality laws then apply directly to the supplier. -/
theorem response {r : Request} {m : MemoryState} {s : Word}
    (small : r.input.wire.length ≤ 2560) (audit : r.audit.length ≤ 4096)
    (planned : Window.plan .rows r.input.wire.length r.audit.length r.owner.steps s =
      some (Choice.rows.account r.input.wire.length r.audit.length,r.owner.cells))
    (active : r.owner.cells.toNat ≠ 0)
    (covered : (WithPolicy.quotes p r (WithPolicy.run p r m)).Covered
      ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩)
    (calls : (account p r.input.wire.length r.audit.length).calls ≤ r.input.calls.toNat)
    (frames : 2 ≤ r.owner.frames.toNat) : Window.Paid p r m := by
  obtain ⟨w,done,h⟩ := Window.complete .rows _ _ r.owner.steps s small audit
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans done))
  have paid := Window.Paid.of_chosen Choice.rows.meter (r := r) (m := m)
    (by rw [← WithPolicy.quotes_eq rate]; exact covered) calls frames h active
  exact ⟨covered,paid.calls,frames,paid.safe⟩

end

/-- Certify once for all requests, grant choices and prior scratch
contents. This covers the actual bytes and debits of all three guests.
A full grant reduces delivery to the application and sink conditions. -/
theorem submitted {st provider key} (s : Plugin.Fit.Change st provider key true)
    (anchor : Plugin.Lookup.parse s.client = .ok Allowance.Records.fieldClient.parsed)
    {b : Plugin.Lookup.Client} (parsed : Plugin.Lookup.parse s.candidate = .ok b)
    {pipe : Plugin.Pipeline} (priced : b.priced = .inr pipe)
    {bytes : ByteArray} (image : Plugin.Pipeline.Certificate pipe bytes b.ports b.lookup) :
    ∃ p : Policy, p.code = pipe ∧ p.binary = bytes ∧ p.cap = image.bill ∧
      p.rate = Choice.rows.provider.rate ∧
      (∀ n, p.operations n = (Plugin.Pipeline.Artifact.mk bytes image).opsAt [n] []) ∧
      ∀ (r : Request) (m : MemoryState), r.input.wire.length ≤ 13104 →
        let a := account p r.input.wire.length r.audit.length
        let t := BatchMeter.WithPolicy.measure p r m
        t.bill.ops ≤ a.guestOps ∧ t.calls ≤ a.calls ∧
        ((WithPolicy.quotes p r t.receipt).Covered
          ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩ →
          a.calls ≤ r.input.calls.toNat → Within a.owner r.owner.budget →
          ∀ report, t.receipt.sent = some report ↔ ∃ xs, WithPolicy.Accepted r xs report) := by
  obtain ⟨p,code,bin,cap,rate,table⟩ := Allowance.Records.installs_table s anchor parsed priced image
  refine ⟨p,code,bin,cap,rate,fun n => (table n).2,?_⟩
  intro r m wire
  obtain ⟨_,calls,charged,within,_⟩ := reserved rate r m wire
  have guest := BatchMeter.WithPolicy.checked p r m
  refine ⟨Nat.le_trans charged within,?_,?_⟩
  · rw [guest.calls]
    exact calls
  · rw [guest.receipt]
    exact fun gates credits owner ys => funded_iff rate r m ys wire gates credits owner

end Installed
end Lorenz.Library.Batch
