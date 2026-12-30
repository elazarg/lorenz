import Proofs.BatchForecast

/-!
# A single account for an admitted wire

Only the byte count and current audit length are known at admission.
The host lends a source grant to each guest it reaches, passes the
remaining credit balance and funds the owner separately.
-/
namespace Lorenz.Library.Batch.WithPolicy
open Scalar Payout.Natural
open Allowance (Policy)
open Named.Next (Within)
open BatchForecast (Meter)

structure Account where
  source : Budget
  owner : Budget
  calls : Nat
  guestOps : Nat
  deriving Repr, DecidableEq

variable {p : Policy} (u : Meter p)

/-- A canonical input longer than 2560 bytes cannot encode a legal
batch of at most 512 words. Still pay for the decoder in this case. -/
def forecast (b d : Nat) : Account :=
  if b ≤ 2560 then
    ⟨(envelope p b).total, ownerQuote d (min (maxReport b) (4096-d)), maxCalls b, u.atLength b⟩
  else
    ⟨(Batch.envelope b).decoder, ⟨0,0,0⟩, 1, u.atLength b⟩

/-- Even a premature stop, a bad record or a failed query remains
within the reservation. The owner budget can complete any report
which reaches it. It does not buy additional audit capacity. -/
theorem reserved (mono : Monotone p) (r : Request) (m : MemoryState)
    (fits : r.input.wire.length ≤ 13104) :
    let x := run p r m
    let t := BatchMeter.WithPolicy.measure p r m
    let a := forecast u r.input.wire.length r.audit.length
    Within (quotes p r x).total a.source ∧ x.spent ≤ a.calls ∧
    t.bill.ops ≤ t.quote ∧ t.quote ≤ a.guestOps ∧
    (∀ ys, x.initial.sent = some ys → r.audit.length + ys.length ≤ 4096 →
      CanWrite r.audit.length ys.length a.owner) := by
  let s := reference p r m
  have cost := u.observed r m
  have limits := lengths s m (Nat.le_refl r.input.wire.length)
  rw [← same_receipt] at limits
  dsimp only [forecast]
  split
  · have h := budget p mono r m (Nat.le_refl _)
    refine ⟨h.2.2,Nat.le_trans h.1 (Nat.min_le_right ..),cost.1,cost.2,?_⟩
    intro ys sent size
    exact ownerQuote_covers (Nat.le_min.mpr ⟨limits.report sent,by omega⟩)
  · next large =>
    have excess : 2560 < s.input.wire.length := Nat.lt_of_not_le large
    obtain ⟨absent,_,calls⟩ := tooLong s m excess
    have fixed := decoder_quote s m excess fits
    rw [same_receipt]
    refine ⟨?_,calls,cost.1,cost.2,?_⟩
    · change Within (quotes p r (Batch.run s m)).total (Batch.envelope s.input.wire.length).decoder
      have eq : Batch.quotes r (Batch.run s m) = Batch.quotes s (Batch.run s m) := rfl
      simp only [quotes,eq,fixed,absent,Option.isSome_none,Bool.false_eq_true,ite_false]
      simp [Quotes.total,Within]
    · intro ys sent
      rw [BatchPrefix.Receipt.sent,absent] at sent
      contradiction


/-- The host grants the certified price when each stage actually runs.
The sum and peak of those grants need only the `forecast` above. -/
def Paid (r : Request) (m : MemoryState) : Prop :=
  let a := forecast u r.input.wire.length r.audit.length
  let q := quotes p r (run p r m)
  q.Covered ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩ ∧
    a.calls ≤ r.input.calls.toNat ∧ Within a.owner r.owner.budget

/-- With resources out of the way, delivery depends only on the input
format, application rules, snapshot, audit space and sink. -/
def Accepted (r : Request) (xs report : List Word) : Prop :=
  r.input.words = Varint.encode xs ∧ xs.length ≤ 512 ∧
  Allowance.Valid xs r.input.control ∧ Allowance.Balances r.input.lookup (grouped xs) report ∧
  r.audit.length + report.length ≤ 4096 ∧ r.publish report = true

theorem funded_iff (r : Request) (m : MemoryState) (report : List Word)
    (fits : r.input.wire.length ≤ 13104) (paid : Paid u r m) :
    (run p r m).sent = some report ↔ ∃ xs, Accepted r xs report := by
  rw [sent_iff]
  apply exists_congr
  intro xs
  constructor
  · rintro ⟨_,wire,auth,valid,balances,room,_,_,_,sink⟩
    exact ⟨wire,auth.1,valid,balances,room,sink⟩
  · rintro ⟨wire,small,valid,balances,room,sink⟩
    let s := reference p r m
    have sizes := Varint.Encoder.length xs
    rw [← wire,r.input.length] at sizes
    have short : r.input.wire.length ≤ 2560 := by omega
    have words : xs.length ≤ maxDecoded r.input.wire.length := Nat.le_min.mpr ⟨small,sizes.1⟩
    have groups : (grouped xs).length ≤ maxGroups r.input.wire.length := by
      have := Allowance.grouped_bound xs
      unfold maxGroups
      omega
    unfold Paid at paid
    rw [same_receipt] at paid
    simp only [forecast,ite_eq_left short,Quotes.Covered,quotes,Batch.quotes] at paid
    obtain ⟨⟨decide,policy,transport⟩,calls,owner⟩ := paid
    have enough : (grouped xs).length + 3 ≤ r.input.calls.toNat :=
      Nat.le_trans (Nat.add_le_add_right groups 3) calls
    have hit := attempts s m
    have raw := hit.1.mpr fits
    have decoded : Varint.Funded r.input.wire.length r.input.decode.budget := by
      rw [ite_eq_left raw,Varint.price] at decide
      simpa [Varint.Funded,fits,Within,Nat.two_mul] using decide
    have seen : (BatchPrefix.run r.input m.input).decoded = some xs :=
      (BatchPrefix.decoded_iff ..).mpr ⟨decoded,by omega,wire⟩
    have payload : (Batch.run s m).initial.decoded = some xs :=
      (BatchPrefix.decoded_iff s.input m.input xs).mpr
        ⟨decoded,by change 0 < r.input.calls.toNat; omega,wire⟩
    have visit := hit.2.1.mpr ⟨xs,payload,small⟩
    rw [ite_eq_left visit,payload,Option.getD_some,p.price] at policy
    have funded : p.Funded xs.length r.input.policy.budget := ⟨small,policy⟩
    have orig := (reference_funded p r m seen).mpr funded
    have ready : BatchPrefix.Ready s.input xs report :=
      ⟨decoded,wire,orig,valid,by change _ ≤ r.input.calls.toNat; omega,balances⟩
    have sent := (BatchPrefix.sent_iff s.input m.input report).mpr ⟨xs,ready⟩
    have append := hit.2.2.mpr ⟨report,sent,room⟩
    have release : (Batch.run s m).initial.sent = some report := sent
    rw [ite_eq_left append,release,Option.getD_some,BatchAppend.price] at transport
    refine ⟨decoded,wire,funded,valid,balances,room,⟨by omega,?_⟩,enough,?_,sink⟩
    · simpa [Within,Nat.two_mul,Nat.add_assoc] using transport
    · apply ((ownerQuote_iff ..).mp owner).mono
      have size := ready.length.1
      unfold maxReport
      omega

end Lorenz.Library.Batch.WithPolicy
