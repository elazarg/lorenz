import Proofs.AllowanceModel
import Proofs.PayoutNatural

/-!
# Group a checked batch before consulting the allowance service

The payee order and natural totals are those of payout. A policy giving
each payee the largest word makes payout's cap test unconditional. This
policy occurs only in the proof. Grouping itself performs no lookups.
-/
namespace Lorenz.Library.Allowance
open Scalar Payout
open Payout.Natural (records payees total grouped)

/-- Every pair is complete, every amount is positive, and the natural
sum of all amounts is exactly the caller's control word. -/
def Valid (batch : List Word) (control : Word) : Prop :=
  batch.length % 2 = 0 ∧ (∀ row ∈ records batch, 0 < row.2) ∧ total batch = control.toNat

instance (batch : List Word) (control : Word) : Decidable (Valid batch control) := by
  unfold Valid
  infer_instance

def encode (rows : List (Word × Nat)) : List Word :=
  rows.flatMap fun row => [row.1,BitVec.ofNat 32 row.2,0]

private def maximum : Word := 0xffffffff

private def unrestricted (keys : List Word) : List Word :=
  keys.flatMap fun k => [k,maximum]

private theorem caps (keys : List Word) :
    (unrestricted keys).length % 2 = 0 ∧
    ∀ k ∈ keys, firstCap k (unrestricted keys) = some maximum ∧
      Natural.cap k (unrestricted keys) = maximum.toNat := by
  induction keys with
  | nil => simp [unrestricted]
  | cons j ks ih =>
    rw [show unrestricted (j :: ks) = j :: maximum :: unrestricted ks from rfl]
    constructor
    · simp only [List.length_cons]
      omega
    · intro k mem
      by_cases h : k = j
      · subst k
        simp [firstCap,Natural.cap,records]
      · have tail := ih.2 k ((List.mem_cons.mp mem).resolve_left h)
        simpa [firstCap,Natural.cap,records,List.lookup_cons,h,beq_eq_false_iff_ne.mpr h] using tail

private theorem valid_iff (batch : List Word) (control : Word) :
    Natural.Valid batch (unrestricted (payees batch)) control ↔ Valid batch control := by
  obtain ⟨complete,all⟩ := caps (payees batch)
  constructor
  · rintro ⟨even,_,paid,balanced,_⟩
    exact ⟨even,paid,balanced⟩
  · rintro ⟨even,paid,balanced⟩
    refine ⟨even,complete,paid,balanced,fun k mem => ?_⟩
    rw [(all k mem).2]
    exact Nat.le_trans (Natural.amount_le_total k batch) (by
      rw [balanced]
      exact Nat.le_of_lt_succ control.isLt)

/-- Insert the initially empty field after each complete payout record. -/
private def pad : List Word → List Word
  | k :: x :: rest => k :: x :: 0 :: pad rest
  | _ => []

private theorem pad_encode (rows : List (Word × Nat)) :
    pad (Natural.encode rows) = encode rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [Natural.encode,encode,List.flatMap_cons,List.cons_append,List.nil_append,pad] at *
    rw [ih]

private theorem groupFrom_eq (batch policy : List Word) (pos left : Word) (xs : List Word)
    (all : ∀ k ∈ payees xs, firstCap k policy = some maximum) :
    groupFrom batch pos left xs = (payoutFrom false batch policy pos left xs).map pad := by
  match xs with
  | [] =>
    simp only [groupFrom,payoutFrom]
    split <;> rfl
  | [_] => rfl
  | k :: x :: tail =>
    simp only [payees,records,List.map_cons,List.forall_mem_cons] at all
    have fits : Batch.amount k batch ≤ maximum :=
      BitVec.le_def.mpr (Nat.le_of_lt_succ (Batch.amount k batch).isLt)
    simp only [groupFrom,payoutFrom,all.1,Option.getD_some,true_or,true_implies,
      ne_eq,show maximum ≠ 0 by decide,fits,not_false_eq_true,and_true]
    split
    · rw [groupFrom_eq batch policy _ _ tail all.2]
      cases payoutFrom false batch policy (pos+1+1) (left-x) tail with
      | none => rfl
      | some ys =>
        cases Batch.firstAt k pos 0 batch <;> rfl
    · rfl

private theorem group_eq (batch : List Word) (control : Word) :
    group batch control =
      (payout false batch (unrestricted (payees batch)) control).map pad := by
  rw [group,payout,ite_eq_left (caps _).1]
  exact groupFrom_eq _ _ _ _ _ (fun k mem => ((caps _).2 k mem).1)

/-- Acceptance depends on the complete input, even for a repeated key. -/
theorem accepted_iff (batch : List Word) (control : Word) :
    (group batch control).isSome = true ↔ Valid batch control := by
  rw [group_eq,Option.isSome_map,Natural.accepted_iff,valid_iff]

/-- Word offsets must fit to identify first occurrences. The validity
test agrees with the natural total at every input length. -/
theorem group_iff (batch : List Word) (control : Word) (out : List Word)
    (small : batch.length < 2^32) :
    group batch control = some out ↔ Valid batch control ∧ out = encode (grouped batch) := by
  simp only [group_eq,Option.map_eq_some_iff,Natural.payout_iff _ _ _ _ _ small,valid_iff]
  constructor
  · rintro ⟨ys,⟨valid,rfl⟩,rfl⟩
    exact ⟨valid,pad_encode _⟩
  · rintro ⟨valid,rfl⟩
    exact ⟨_,⟨valid,rfl⟩,pad_encode _⟩

/-- Each natural sum fits in the amount field of its triple. -/
theorem Valid.fits {batch : List Word} {control : Word} (v : Valid batch control)
    (row : Word × Nat) (mem : row ∈ grouped batch) : row.2 < 2^32 := by
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.lt_of_le_of_lt (Natural.amount_le_total key batch) (v.2.2 ▸ control.isLt)

@[simp] theorem encode_length (rows : List (Word × Nat)) :
    (encode rows).length = 3 * rows.length := by
  simp [encode,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

private theorem distinct_le (keys : List Word) : keys.eraseDups.length ≤ keys.length := by
  match keys with
  | [] => exact Nat.le_refl _
  | k :: ks =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (distinct_le _) (List.length_filter_le ..))
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem payees_le (batch : List Word) : 2 * (payees batch).length ≤ batch.length := by
  match batch with
  | [] | [_] => exact Nat.zero_le _
  | _ :: _ :: xs =>
    have rest := payees_le xs
    simp only [payees,records,List.map_cons,List.length_cons] at rest ⊢
    omega

/-- Each distinct payee requires at least one complete input pair. -/
theorem grouped_bound (batch : List Word) : 2 * (grouped batch).length ≤ batch.length := by
  simp only [grouped,List.length_map]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (distinct_le _)) (payees_le batch)

/-- The application limit counts words. The lookup limit counts triples. -/
theorem count_le {batch : List Word} (small : batch.length ≤ 512) :
    (grouped batch).length ≤ 256 := by
  have := grouped_bound batch
  omega

theorem length_le {batch out : List Word} {control : Word}
    (small : batch.length ≤ 512) (ok : group batch control = some out) :
    out.length ≤ 3 * 256 := by
  rw [((group_iff _ _ _ (by omega)).mp ok).2,encode_length]
  exact Nat.mul_le_mul_left 3 (count_le small)

/-- Read the payee and amount from each complete triple. -/
def readRows : List Word → List (Word × Nat)
  | k :: x :: _ :: tail => (k,x.toNat) :: readRows tail
  | _ => []

private theorem readRows_pad (xs : List Word) : readRows (pad xs) = records xs := by
  match xs with
  | [] | [_] => rfl
  | _ :: _ :: tail => rw [pad,readRows,records,readRows_pad tail]

/-- Decoding the actual words recovers the exact natural amounts in
first-occurrence order. Their sum is the control total, without wrap. -/
structure Grouping (batch : List Word) (control : Word) (out : List Word) : Prop where
  valid : Valid batch control
  complete : out.length = 3 * (readRows out).length
  exactAmounts : readRows out = grouped batch
  order : (readRows out).map Prod.fst = (payees batch).eraseDups
  unique : ((readRows out).map Prod.fst).Nodup
  conserved : ((readRows out).map Prod.snd).sum = control.toNat

theorem grouping {batch out : List Word} {control : Word}
    (small : batch.length < 2^32) (ok : group batch control = some out) :
    Grouping batch control out := by
  obtain ⟨v,rfl⟩ := (group_iff _ _ _ small).mp ok
  have full := (valid_iff _ _).mpr v
  have paid := Natural.settlement small
    ((Natural.payout_iff false _ _ _ _ small).mpr ⟨full,rfl⟩)
  have eq : readRows (encode (grouped batch)) = records (Natural.encode (grouped batch)) := by
    rw [← pad_encode,readRows_pad]
  refine ⟨v,?_,eq.trans paid.exactAmounts,?_,?_,?_⟩
  · rw [encode_length,eq,paid.exactAmounts]
  · rw [eq]; exact paid.order
  · rw [eq]; exact paid.unique
  · rw [eq]; exact paid.conserved

end Lorenz.Library.Allowance
