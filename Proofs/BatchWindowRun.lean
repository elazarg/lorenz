import Proofs.BatchWindow
import Proofs.BatchAccount

/-! A partial owner grant can guarantee an offer on every report that
reaches the append guest. The host still decides whether to publish. -/
namespace Lorenz.Library.Batch.Window
open Scalar
open Named.Next (Within)
open Payout.Natural (grouped)
open BatchAppend (observation fits packet)
open WithPolicy (Accepted reference same_receipt)

def count (b d : Nat) := min (maxGroups b) ((4096-d)/3)

/-- Keep the transport and credit requirements of the full forecast.
Only the logical owner grant changes. -/
structure Paid (p : Allowance.Policy) (r : Request) (m : MemoryState) : Prop where
  covered : (WithPolicy.quotes p r (WithPolicy.run p r m)).Covered
    ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩
  calls : (if r.input.wire.length ≤ 2560 then maxCalls r.input.wire.length else 1) ≤
    r.input.calls.toNat
  frames : 2 ≤ r.owner.frames.toNat
  safe : Safe r.audit.length (count r.input.wire.length r.audit.length)
    r.owner.steps.toNat r.owner.cells.toNat

/-- A right arm carries only the refusal footer. A left arm carries the
report even when the external sink declines it. Both offers cost a call. -/
structure Offer (r : Request) (m : MemoryState) (x : Receipt) (ys : List Word) : Prop where
  triples : ys.length = 3*x.initial.queries.length
  bounded : x.initial.queries.length ≤ count r.input.wire.length r.audit.length
  spent : x.spent = x.initial.queries.length + 3
  wire : (BatchAppend.raw r.audit ys r.owner.steps r.owner.cells r.owner.frames
    r.transport.steps r.transport.cells r.transport.frames (remaining r x.initial)
    (BatchPrefix.stageWords ys m.append) (accept r ys)).1.bind Plugin.Outcome.sent =
      some (packet r.audit ys r.owner.cells.toNat)
  reply : x.reply = some
    (if fits r.audit.length ys.length r.owner.cells.toNat ∧ r.publish ys = true then 4 else 3,
     some (observation r.audit ys r.owner.cells.toNat))
  sent : x.sent =
    if fits r.audit.length ys.length r.owner.cells.toNat ∧ r.publish ys = true then some ys else none

variable {p : Allowance.Policy} {r : Request} {m : MemoryState} {ys : List Word}

/-- Use the existing forecast for calls and the nonzero choice for the
owner. The proof of an offer itself needs no instruction-price model. -/
theorem Paid.of_chosen (u : BatchForecast.Meter p) {space : Nat}
    (covered : (WithPolicy.quotes p r (WithPolicy.run p r m)).Covered
      ⟨r.input.decode.budget,r.input.policy.budget,r.transport.budget⟩)
    (calls : (WithPolicy.forecast u r.input.wire.length r.audit.length).calls ≤ r.input.calls.toNat)
    (frames : 2 ≤ r.owner.frames.toNat)
    (selected : r.owner.cells.toNat = choose r.audit.length
      (count r.input.wire.length r.audit.length) r.owner.steps.toNat space)
    (active : r.owner.cells.toNat ≠ 0) : Paid p r m := by
  refine ⟨covered,?_,frames,?_⟩
  · unfold WithPolicy.forecast at calls
    split at calls <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact calls
  · rw [selected] at active ⊢
    exact chosen active

private theorem attempted (p : Allowance.Policy) (r : Request) (m : MemoryState) :
    let x := WithPolicy.run p r m
    x.reply.isSome ↔ ∃ report, x.initial.sent = some report ∧ r.audit.length + report.length ≤ 4096 := by
  rw [same_receipt]
  exact (attempts (reference p r m) m).2.2

private theorem transferred (sent : (WithPolicy.run p r m).initial.sent = some ys) :
    let x := (WithPolicy.run p r m).initial
    ys.length = 3*x.queries.length ∧ x.spent = x.queries.length + 2 ∧
    x.queries.length ≤ maxGroups r.input.wire.length ∧ r.input.wire.length ≤ 2560 := by
  rw [same_receipt] at sent ⊢
  let s := reference p r m
  obtain ⟨xs,ok⟩ := (BatchPrefix.sent_iff s.input m.input ys).mp sent
  obtain ⟨log,fee,_⟩ := BatchPrefix.paid s.input m.input xs ys ok
  have size := (Varint.Encoder.length xs).2
  rw [← ok.2.1,s.input.length] at size
  have small := ok.2.2.1.1
  have n : (Batch.run s m).initial.queries.length = (grouped xs).length := by
    change (BatchPrefix.run s.input m.input).queries.length = _
    rw [log,Allowance.requests,List.length_map]
  refine ⟨by rw [n,ok.length.1],by rw [n]; exact fee,
    (lengths s m (Nat.le_refl _)).queries,?_⟩
  change s.input.wire.length ≤ 2560
  omega

/-- Even a reservation refusal gets an actual owner packet. The two
internal transfers, every distinct lookup and the final offer are charged. -/
theorem offer (paid : Paid p r m) (sent : (WithPolicy.run p r m).initial.sent = some ys)
    (room : r.audit.length + ys.length ≤ 4096) :
    Offer r m (WithPolicy.run p r m) ys := by
  let x := WithPolicy.run p r m
  obtain ⟨triples,fee,groups,short⟩ := transferred sent
  have bound : x.initial.queries.length ≤ count r.input.wire.length r.audit.length :=
    Nat.le_min.mpr ⟨groups,by unfold x; omega⟩
  have billed : (bill r ys.length).Fits r.owner.budget := by
    have h := paid.safe _ bound
    rw [bill,triples]
    exact ⟨h.1,h.2.1,Nat.le_trans h.2.2 paid.frames⟩
  have credit : 0 < r.input.calls.toNat - x.initial.spent := by
    have calls := paid.calls
    rw [ite_eq_left short,maxCalls] at calls
    unfold x
    omega
  have funded : BatchAppend.Funded ys.length r.transport.budget := by
    have hit := (attempted p r m).mpr ⟨ys,sent,room⟩
    have grant := paid.covered.2.2
    simp only [WithPolicy.quotes,Batch.quotes,ite_eq_left hit,sent,Option.getD_some,
      BatchAppend.price] at grant
    exact ⟨by omega,by simpa [Within,Nat.two_mul,Nat.add_assoc] using grant⟩
  have proposal : x.reply = some
      (if fits r.audit.length ys.length r.owner.cells.toNat ∧ r.publish ys = true then 4 else 3,
       some (observation r.audit ys r.owner.cells.toNat)) := by
    unfold bill at billed
    change x.initial.sent.bind (append r m.append x.initial) = _
    rw [sent,Option.bind_some,append_eq,ite_eq_left room,reply,
      BatchAppend.expected,ite_eq_left funded,BatchAppend.logical,ite_eq_left billed]
    simp only [BatchAppend.settle,ite_eq_left credit,accept,Bool.and_eq_true,
      BatchAppend.left_observation]
    rfl
  refine ⟨triples,bound,?_,?_,proposal,?_⟩
  · rw [Receipt.spent,proposal,fee]
    rfl
  · rw [BatchAppend.wire _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
        (fun _ => BatchPrefix.staged _ _),remaining_value,ite_eq_left]
    exact ⟨funded,billed,credit⟩
  · rw [Receipt.sent,proposal,sent,Option.map_some]
    split <;> rfl

/-- No terminal credit is spent on an absent or overlong report. There
is no silent denial on any path that starts the append guest. -/
theorem accounted (paid : Paid p r m) :
    let x := WithPolicy.run p r m
    (x.reply.bind Prod.snd).isSome = x.reply.isSome ∧
    x.spent = x.initial.spent + (if x.reply.isSome then 1 else 0) := by
  dsimp only
  by_cases hit : (WithPolicy.run p r m).reply.isSome
  · obtain ⟨ys,sent,room⟩ := (attempted p r m).mp hit
    rw [Receipt.spent,(offer paid sent room).reply]
    exact ⟨rfl,rfl⟩
  · rw [Receipt.spent,Option.not_isSome_iff_eq_none.mp hit]
    exact ⟨rfl,rfl⟩

theorem offered_iff (paid : Paid p r m) :
    let x := WithPolicy.run p r m
    (x.reply.bind Prod.snd).isSome ↔
      ∃ report, x.initial.sent = some report ∧ r.audit.length + report.length ≤ 4096 := by
  dsimp only
  rw [(accounted paid).1]
  exact attempted p r m

theorem Offer.audit {x : Receipt} (h : Offer r m x ys) :
    x.audit r.audit =
      if capacity r.audit.length x.initial.queries.length ≤ r.owner.cells.toNat ∧
          r.publish ys = true then r.audit ++ ys else r.audit := by
  rw [Receipt.audit,h.sent,capacity,← h.triples]
  unfold fits
  split <;> simp

/-- An authorized wire reaches the owner boundary independently of the
eventual allocation and sink decisions. -/
theorem transfer (paid : Paid p r m) {xs : List Word}
    (wire : r.input.words = Varint.encode xs) (small : xs.length ≤ 512)
    (valid : Allowance.Valid xs r.input.control)
    (balances : Allowance.Balances r.input.lookup (grouped xs) ys) :
    (WithPolicy.run p r m).initial.sent = some ys ∧ ys.length = 3 * (grouped xs).length := by
  let s := reference p r m
  have size := Varint.Encoder.length xs
  rw [← wire,r.input.length] at size
  have calls := paid.calls
  rw [ite_eq_left (show r.input.wire.length ≤ 2560 by omega),maxCalls,maxGroups,maxDecoded] at calls
  have credit : (grouped xs).length + 2 ≤ r.input.calls.toNat := by
    have := Allowance.grouped_bound xs
    omega
  have hit := attempts s m
  have raw := hit.1.mpr (by change r.input.wire.length ≤ 13104; omega)
  have q := paid.covered
  rw [same_receipt] at q ⊢
  obtain ⟨decoder,policy,_⟩ := q
  simp only [WithPolicy.quotes,Batch.quotes] at decoder policy
  have decoded : Varint.Funded r.input.wire.length r.input.decode.budget := by
    rw [ite_eq_left raw,Varint.price] at decoder
    have fits : r.input.wire.length ≤ 13104 := by omega
    simpa [Varint.Funded,fits,Within,Nat.two_mul] using decoder
  have seen := (BatchPrefix.decoded_iff r.input m.input xs).mpr ⟨decoded,by omega,wire⟩
  have payload : (Batch.run s m).initial.decoded = some xs :=
    (BatchPrefix.decoded_iff s.input m.input xs).mpr
      ⟨decoded,by change 0 < r.input.calls.toNat; omega,wire⟩
  have visit := hit.2.1.mpr ⟨xs,payload,small⟩
  rw [ite_eq_left visit,payload,Option.getD_some,p.price] at policy
  have ok : BatchPrefix.Ready s.input xs ys :=
    ⟨decoded,wire,(WithPolicy.reference_funded p r m seen).mpr ⟨small,policy⟩,
      valid,credit,balances⟩
  exact ⟨(BatchPrefix.sent_iff s.input m.input ys).mpr ⟨xs,ok⟩,ok.length.1⟩

private theorem necessary (sent : (WithPolicy.run p r m).sent = some ys) :
    ∃ xs, Accepted r xs ys ∧ capacity r.audit.length (grouped xs).length ≤ r.owner.cells.toNat := by
  obtain ⟨xs,delivery⟩ := (WithPolicy.sent_iff p r m ys).mp sent
  have len := ((WithPolicy.delivery_iff p r m xs ys).mpr delivery).1.length.1
  obtain ⟨_,wire,auth,valid,balances,room,_,_,write,sink⟩ := delivery
  refine ⟨xs,⟨wire,auth.1,valid,balances,room,sink⟩,?_⟩
  rw [capacity,← len]
  exact write.1

/-- The only condition added to full-budget acceptance is the actual
resize threshold, computed from the number of distinct payees. -/
theorem funded_iff (paid : Paid p r m) (ys : List Word) :
    (WithPolicy.run p r m).sent = some ys ↔
      ∃ xs, Accepted r xs ys ∧ capacity r.audit.length (grouped xs).length ≤ r.owner.cells.toNat := by
  refine ⟨necessary,?_⟩
  rintro ⟨xs,⟨wire,small,valid,balances,room,sink⟩,space⟩
  obtain ⟨sent,len⟩ := transfer paid wire small valid balances
  rw [(offer paid sent room).sent,ite_eq_left]
  rw [capacity,← len] at space
  exact ⟨space,sink⟩

/-- Choosing the greatest safe grant preserves every delivery attainable
by replacing the owner's cell grant with any other safe offer. -/
theorem dominates (paid : Paid p r m) {space : Nat}
    (selected : r.owner.cells.toNat = choose r.audit.length
      (count r.input.wire.length r.audit.length) r.owner.steps.toNat space)
    (cells : Word) (le : cells.toNat ≤ space)
    (safe : Safe r.audit.length (count r.input.wire.length r.audit.length)
      r.owner.steps.toNat cells.toNat)
    (sent : (WithPolicy.run p {r with owner := {r.owner with cells}} m).sent = some ys) :
    (WithPolicy.run p r m).sent = some ys := by
  obtain ⟨xs,ok,room⟩ := necessary sent
  refine (funded_iff paid ys).mpr ⟨xs,ok,?_⟩
  rw [selected]
  exact Nat.le_trans room (greatest le safe)

end Lorenz.Library.Batch.Window
