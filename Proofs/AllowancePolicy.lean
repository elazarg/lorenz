import Proofs.Allowance
import Proofs.AllowanceNatural

/-! A statement about the policy table need not mention word offsets,
private buffers or the compiler. For a valid batch the only authorized
keys are its distinct payees in first-occurrence order. A published
report balances every amount exactly against its own table entry. -/
namespace Lorenz.Library.Allowance
open Plugin Scalar
open Payout.Natural (payees grouped)

variable (lookup : Lookup.Host)

/-- The reported amount is the full natural sum for that payee.
The balance and the amount add up to the value supplied by the host. -/
def Balances : List (Word × Nat) → List Word → Prop
  | [], out => out = []
  | (key,total) :: rest, out =>
    ∃ (cap amount balance : Word) (tail : List Word),
      lookup key = .found cap ∧ amount.toNat = total ∧
      total + balance.toNat = cap.toNat ∧ Balances rest tail ∧
      out = key :: amount :: balance :: tail

def requests (ps : List (Word × Nat)) :=
  ps.map fun p => (⟨p.1,lookup p.1⟩ : Lookup.Query)

private theorem row_plan (ps : List (Word × Nat)) :
    (List.range ps.length).map (Lookup.rowQuery spec lookup (encode ps)) = requests lookup ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    have next : Lookup.rowQuery spec lookup (encode (p :: ps)) ∘ Nat.succ =
        Lookup.rowQuery spec lookup (encode ps) := by
      funext i
      simp [Lookup.rowQuery,spec,encode,Nat.succ_mul]
    rw [next,ih]
    rfl

private theorem filled (ps : List (Word × Nat)) (n : Nat) (h : ps.length ≤ 256) :
    Lookup.fill spec lookup (encode ps) n =
      Lookup.rows spec lookup ps.length (encode ps) n := by
  simp [Lookup.fill,Lookup.Spec.valid,encode_length,spec,h]

private theorem balanced_iff (ps : List (Word × Nat)) (calls : Nat) (out : List Word)
    (room : ps.length ≤ calls) (fits : ∀ p ∈ ps, p.2 < 2^32) :
    (∃ ys, (Lookup.rows spec lookup ps.length (encode ps) calls).result = .done ys ∧
      report ys = some out) ↔ Balances lookup ps out := by
  induction ps generalizing calls out with
  | nil => simp [Lookup.rows,report,Balances,eq_comm]
  | cons p ps ih =>
    obtain ⟨key,total⟩ := p
    have fit : total < 2^32 := fits _ List.mem_cons_self
    cases calls with
    | zero => simp at room
    | succ calls =>
      have rest := ih calls
      have num : (BitVec.ofNat 32 total).toNat = total := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
      have exactWord (amount : Word) :
          amount.toNat = total ↔ amount = BitVec.ofNat 32 total := by
        exact ⟨fun h => BitVec.eq_of_toNat_eq (h.trans num.symm),
          fun h => (congrArg BitVec.toNat h).trans num⟩
      have cons : encode ((key,total) :: ps) = key :: BitVec.ofNat 32 total :: 0 :: encode ps := rfl
      cases reply : lookup key with
      | abort | missing =>
        simp [Lookup.rows,cons,spec,reply,Balances]
      | found cap =>
        have forTail (xs : List Word) := rest xs (by simpa using room)
          (fun p h => fits p (List.mem_cons_of_mem _ h))
        simp only [List.length_cons,cons,Lookup.rows,spec,List.getElem?_cons_zero,
          Option.getD_some,reply,Lookup.Scan.record,List.take_succ_cons,List.take_zero,
          List.drop_succ_cons,List.drop_zero]
        simp only [Balances,reply,Lookup.Reply.found.injEq,exactWord,← forTail]
        unfold Lookup.Scan.prepend
        split <;> rename_i h <;> simp [h,report_cons_iff,num,spec]

variable (batch : List Word) (control : Word) (calls : Nat) (host : Delivery.Host)

/-- The producer validates the whole batch before even one key is disclosed.
The observed key list is a prefix of the distinct payees, including when
a missing value, interruption or credit boundary cuts the scan short. -/
theorem authorized (b : Budget) :
    let r := decision batch control b calls lookup host
    (r.queries ≠ [] → Funded batch.length b ∧ Valid batch control) ∧
      r.queries <+: requests lookup (grouped batch) ∧
      (r.queries.map Lookup.Query.key).Nodup ∧ 2*r.queries.length ≤ batch.length := by
  simp only [decision]
  split
  · rename_i paid
    have small : batch.length < 2^32 := Nat.lt_of_le_of_lt paid.1 (by decide)
    unfold model
    cases hg : group batch control with
    | none => simp [Lookup.stopped]
    | some xs =>
      obtain ⟨ok,rfl⟩ := (group_iff _ _ _ small).mp hg
      let ps := grouped batch
      let q := Lookup.fill spec lookup (encode ps) calls
      have ordered : q.queries <+: requests lookup ps := by
        have ord := Lookup.fill_ordered spec lookup (encode ps) calls
        rw [encode_length,show spec.stride = 3 from rfl,Nat.mul_div_cancel_left _ (by decide),
          row_plan] at ord
        exact ord
      have unique : ((requests lookup ps).map Lookup.Query.key).Nodup := by
        have g := grouping small hg
        have keyOnce := g.unique
        rw [g.exactAmounts] at keyOnce
        simpa [requests,ps,Function.comp_def] using keyOnce
      have bound := grouped_bound batch
      have size : q.queries.length ≤ ps.length := by
        simpa [requests] using ordered.length_le
      have count : 2 * q.queries.length ≤ batch.length :=
        Nat.le_trans (Nat.mul_le_mul_left 2 size) bound
      have nodup := unique.sublist (ordered.map Lookup.Query.key).sublist
      simp only
      split <;> exact ⟨fun _ => ⟨paid,ok⟩,ordered,nodup,count⟩
  · simp [Lookup.denied]

section
variable (steps cells frames grant : Word) (mem : Memory.Words)
    (len : batch.length < 2^32)
    (loaded : Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch)
include len loaded

/-- A host sees an offer exactly when the batch and control agree,
all distinct payees have adequate caps, and credits cover those queries
and one publication. This includes a refused or interrupted offer. -/
theorem publication_iff (out : List Word) :
    (invoke batch control steps cells frames grant mem lookup host).bind
      (fun r => r.publication.sent) = some out ↔
      Funded batch.length (allowance steps cells frames) ∧ Valid batch control ∧
      (grouped batch).length < grant.toNat ∧ Balances lookup (grouped batch) out := by
  rw [offered batch control steps cells frames grant mem lookup host len loaded out]
  apply and_congr_right
  intro paid
  have bound := count_le paid.1
  constructor
  · rintro ⟨xs,ys,g,done,credit,sent⟩
    obtain ⟨v,rfl⟩ := (group_iff _ _ _ len).mp g
    rw [encode_length,Nat.mul_div_cancel_left _ (by decide)] at credit
    rw [filled lookup _ _ bound] at done
    exact ⟨v,credit,(balanced_iff lookup _ _ _ (Nat.le_of_lt credit) v.fits).mp ⟨ys,done,sent⟩⟩
  · rintro ⟨v,credit,valid⟩
    obtain ⟨ys,done,sent⟩ := (balanced_iff lookup _ _ _ (Nat.le_of_lt credit) v.fits).mpr valid
    refine ⟨encode (grouped batch),ys,(group_iff _ _ _ len).mpr ⟨v,rfl⟩,?_,?_,sent⟩
    · rwa [filled lookup _ _ bound]
    · rwa [encode_length,Nat.mul_div_cancel_left _ (by decide)]

/-- In particular, an attempted publication cannot omit, duplicate or
reorder a query, even if doing so would leave more credit. -/
theorem complete_log {r : Lookup.Receipt} {out : List Word}
    (ran : invoke batch control steps cells frames grant mem lookup host = some r)
    (sent : r.publication.sent = some out) :
    r.queries = requests lookup (grouped batch) := by
  have ok := (offered batch control steps cells frames grant mem lookup host len loaded out).mp
    (by rw [ran]; exact sent)
  obtain ⟨paid,xs,ys,g,h,_,_⟩ := ok
  obtain ⟨_,rfl⟩ := (group_iff _ _ _ len).mp g
  rw [receipt batch control steps cells frames grant mem lookup host len loaded,Option.some.injEq,
    decision,ite_eq_left paid,model,g] at ran
  simp only [h] at ran
  subst r
  have log := Lookup.fill_queries h
  rw [encode_length,show spec.stride = 3 from rfl,Nat.mul_div_cancel_left _ (by decide),
    row_plan] at log
  exact log

end

end Lorenz.Library.Allowance
