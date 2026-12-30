import Proofs.PayoutRun

/-!
# Exact settlement over the natural numbers

Payee IDs are opaque words. Payments and caps denote natural numbers.
The specification groups complete pairs by key and keeps the first
appearance order. Neither its tests nor its sums use word arithmetic.
-/
namespace Lorenz.Library.Payout
open Scalar

namespace Natural

/-- Read complete pairs. Valid inputs have no trailing key. -/
def records : List Word → List (Word × Nat)
  | k :: x :: xs => (k,x.toNat) :: records xs
  | _ => []

def payees (batch : List Word) := (records batch).map Prod.fst

def total (batch : List Word) := ((records batch).map Prod.snd).sum

def amount (key : Word) (batch : List Word) :=
  (((records batch).filter (fun row => row.1 == key)).map Prod.snd).sum

/-- List lookup returns the first matching cap. Missing keys get zero. -/
def cap (key : Word) (policy : List Word) := ((records policy).lookup key).getD 0

/-- Both inputs end on a pair boundary. Every payment is positive, the
total equals the control amount and every group fits its first cap. -/
def Valid (batch policy : List Word) (control : Word) : Prop :=
  batch.length % 2 = 0 ∧ policy.length % 2 = 0 ∧
  (∀ row ∈ records batch, 0 < row.2) ∧ total batch = control.toNat ∧
  ∀ key ∈ payees batch, amount key batch ≤ cap key policy

instance (batch policy : List Word) (control : Word) : Decidable (Valid batch policy control) := by
  -- Iterate over payees. Generic quantification over words enumerates 2^32 keys.
  letI := List.decidableBAll (fun key => amount key batch ≤ cap key policy) (payees batch)
  unfold Valid
  infer_instance

/-- One mathematical sum per payee in first appearance order. -/
def grouped (batch : List Word) : List (Word × Nat) :=
  (payees batch).eraseDups.map fun key => (key, amount key batch)

def encode (rows : List (Word × Nat)) : List Word :=
  rows.flatMap fun row => [row.1, BitVec.ofNat 32 row.2]

/-- Convert the natural sums back to words only after all checks succeed. -/
def expected (batch policy : List Word) (control : Word) : Option (List Word) :=
  if Valid batch policy control then some (encode (grouped batch)) else none

theorem amount_le_total (key : Word) (batch : List Word) : amount key batch ≤ total batch := by
  unfold amount total
  induction records batch with
  | nil => exact Nat.le_refl _
  | cons row rows ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

private theorem amount_pos {batch : List Word} {key : Word}
    (paid : ∀ row ∈ records batch, 0 < row.2) (seen : key ∈ payees batch) :
    0 < amount key batch := by
  obtain ⟨row, mem, eq⟩ := List.mem_map.mp seen
  refine List.sum_pos_iff_exists_pos_nat.mpr ⟨row.2, ?_, paid row mem⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr eq⟩)

private theorem amount_word (key : Word) (batch : List Word) :
    Batch.amount key batch = BitVec.ofNat 32 (amount key batch) := by
  match batch with
  | [] | [_] => rfl
  | k :: x :: xs =>
    by_cases h : key = k
    · subst k
      simp [Batch.amount, amount_word key xs, amount, records, BitVec.ofNat_add]
    · simp [Batch.amount, amount_word key xs, amount, records, h, Ne.symm h]

private theorem cap_word (key : Word) (policy : List Word) :
    ((firstCap key policy).getD 0).toNat = cap key policy := by
  match policy with
  | [] | [_] => rfl
  | k :: x :: xs =>
    cases h : key == k <;> simp [firstCap, cap, records, List.lookup_cons, h]
    exact cap_word key xs

theorem amount_exact {batch : List Word} {control : Word} (balanced : total batch = control.toNat)
    (key : Word) : (Batch.amount key batch).toNat = amount key batch := by
  have small := Nat.lt_of_le_of_lt (amount_le_total key batch) (balanced ▸ control.isLt)
  rw [amount_word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem nonzero (x : Word) : x ≠ 0 ↔ 0 < x.toNat := by
  rw [Nat.pos_iff_ne_zero]
  exact not_congr BitVec.toNat_inj.symm

private theorem covered_iff {batch policy : List Word} {control key : Word}
    (paid : ∀ row ∈ records batch, 0 < row.2) (balanced : total batch = control.toNat)
    (seen : key ∈ payees batch) :
    Covered batch policy key ↔ amount key batch ≤ cap key policy := by
  have pos := amount_pos paid seen
  simp only [Covered, nonzero, BitVec.le_def, cap_word, amount_exact balanced]
  omega

private theorem checked_some (p : Prop) [Decidable p] (v : Option (List Word)) :
    (if p then v else none).isSome = true ↔ p ∧ v.isSome = true := by
  by_cases h : p <;> simp [h]

private theorem debit (x left : Word) (n : Nat) :
    (x ≠ 0 ∧ x ≤ left) ∧ n = (left - x).toNat ↔
      0 < x.toNat ∧ x.toNat + n = left.toNat := by
  simp only [nonzero, BitVec.le_def]
  by_cases h : x.toNat ≤ left.toNat
  · rw [BitVec.toNat_sub_of_le (show x ≤ left from h)]
    omega
  · simp [h]
    omega

private theorem succeeds (batch policy : List Word) (pos left : Word) (xs : List Word) :
    (payoutFrom false batch policy pos left xs).isSome = true ↔
      xs.length % 2 = 0 ∧ (∀ row ∈ records xs, 0 < row.2) ∧ total xs = left.toNat ∧
        ∀ key ∈ payees xs, Covered batch policy key := by
  match xs with
  | [] =>
    simp only [payoutFrom, Option.isSome_ite]
    simp [records, payees, total]
    rw [← BitVec.toNat_inj, BitVec.toNat_zero, eq_comm]
  | [_] => simp [payoutFrom]
  | key :: x :: tail =>
    rw [payoutFrom]
    simp only [checked_some, Option.isSome_map, succeeds batch policy _ _ tail, true_or,
      true_implies, total, payees, records, List.map_cons, List.sum_cons, List.forall_mem_cons,
      List.length_cons]
    rw [show (tail.length + 1 + 1) % 2 = tail.length % 2 by omega]
    constructor
    · rintro ⟨⟨step,check⟩,pairs,paid,sum,covered⟩
      obtain ⟨pos,eq⟩ := (debit x left (total tail)).mp ⟨step,sum⟩
      exact ⟨pairs,⟨pos,paid⟩,eq,check,covered⟩
    · rintro ⟨pairs,⟨pos,paid⟩,eq,check,covered⟩
      obtain ⟨step,sum⟩ := (debit x left (total tail)).mpr ⟨pos,eq⟩
      exact ⟨⟨step,check⟩,pairs,paid,sum,covered⟩

/-- Validation is independent of the position used for grouping. -/
theorem accepted_iff (fast : Bool) (batch policy : List Word) (control : Word) :
    (payout fast batch policy control).isSome = true ↔ Valid batch policy control := by
  have same : payout fast batch policy control = payout false batch policy control := by
    cases fast
    · rfl
    · exact payout_eq batch policy control
  rw [same, payout, checked_some, succeeds]
  constructor
  · rintro ⟨pairs,complete,paid,sum,covered⟩
    exact ⟨complete,pairs,paid,sum,fun k h => (covered_iff paid sum h).mp (covered k h)⟩
  · rintro ⟨complete,pairs,paid,sum,covered⟩
    exact ⟨pairs,complete,paid,sum,fun k h => (covered_iff paid sum h).mpr (covered k h)⟩

private theorem advance (i : Word) (small : i.toNat + 2 < 2^32) :
    (i + 1 + 1).toNat = i.toNat + 2 := by
  rw [BitVec.add_assoc, BitVec.toNat_add_of_lt]
  · rfl
  · exact small

/-- At and past the current offset, a matching key cannot be earlier. -/
private theorem after (key pos i : Word) (xs : List Word) (start : pos.toNat ≤ i.toNat)
    (small : i.toNat + xs.length < 2^32) : Batch.firstAt key pos i xs = true := by
  have late : ¬i < pos := BitVec.not_lt.mpr start
  match xs with
  | [] => rfl
  | [_] => simp [Batch.firstAt, late]
  | _ :: _ :: tail =>
    simp only [List.length_cons] at small
    have step := advance i (by omega)
    have rest := after key pos (i+1+1) tail (by omega) (by omega)
    rw [Batch.firstAt, rest]
    simp [late]

private theorem first_at (key pos i : Word) (pre xs : List Word)
    (offset : pos.toNat = i.toNat + pre.length) (pairs : pre.length % 2 = 0)
    (small : pos.toNat + xs.length < 2^32) :
    Batch.firstAt key pos i (pre ++ xs) = true ↔ key ∉ payees pre := by
  match pre with
  | [] =>
    simp only [List.length_nil] at offset
    simp [after key pos i xs (by omega) (by omega), payees, records]
  | [_] => simp at pairs
  | k :: _ :: tail =>
    simp only [List.length_cons] at offset pairs
    have step := advance i (by omega)
    have early : i < pos := by rw [BitVec.lt_def]; omega
    have rest := first_at key pos (i+1+1) tail xs (by omega) (by omega) small
    simp only [List.cons_append, Batch.firstAt, Bool.and_eq_true, rest]
    simp [early, payees, records]

private theorem records_append (pre xs : List Word) (pairs : pre.length % 2 = 0) :
    records (pre ++ xs) = records pre ++ records xs := by
  match pre with
  | [] => rfl
  | [_] => simp at pairs
  | _ :: _ :: tail =>
    simp only [List.length_cons] at pairs
    simp [records, records_append tail xs (by omega)]

private theorem add_payee (ks : List Word) (key : Word) :
    (ks ++ [key]).eraseDups = if key ∈ ks then ks.eraseDups else ks.eraseDups ++ [key] := by
  rw [List.eraseDups_append]
  by_cases h : key ∈ ks <;> simp [List.removeAll, h, List.eraseDups_cons]

/-- Payees already encountered, each priced over the entire batch. -/
private def issued (batch pre : List Word) : List Word :=
  encode ((payees pre).eraseDups.map fun key => (key,amount key batch))

private theorem issued_step (batch pre : List Word) (key x : Word) (pairs : pre.length % 2 = 0) :
    issued batch (pre ++ [key,x]) = if key ∈ payees pre then issued batch pre
      else issued batch pre ++ [key,Batch.amount key batch] := by
  have keys : payees (pre ++ [key,x]) = payees pre ++ [key] := by
    simp [payees, records_append pre _ pairs, records]
  unfold issued
  rw [keys, add_payee]
  split
  · rfl
  · simp [encode, amount_word]

private theorem output_from (fast : Bool) (batch policy : List Word)
    (small : batch.length < 2^32) (pre xs : List Word) (pos left : Word) (out : List Word)
    (whole : batch = pre ++ xs) (pairs : pre.length % 2 = 0) (offset : pos.toNat = pre.length)
    (ok : payoutFrom fast batch policy pos left xs = some out) :
    issued batch pre ++ out = encode (grouped batch) := by
  match xs with
  | [] =>
    simp only [List.append_nil] at whole
    rw [payoutFrom] at ok
    split at ok
    · cases ok
      rw [List.append_nil, whole]
      rfl
    · contradiction
  | [_] => simp [payoutFrom] at ok
  | key :: x :: tail =>
    rw [payoutFrom] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨ys,success,rfl⟩ := Option.map_eq_some_iff.mp ok
      have room : pos.toNat + (key :: x :: tail).length < 2^32 := by
        simpa only [whole, List.length_append, offset] using small
      have fresh : Batch.firstAt key pos 0 batch = true ↔ key ∉ payees pre := by
        rw [whole]
        exact first_at key pos 0 pre _ (by simpa using offset) pairs room
      simp only [List.length_cons] at room
      have step := advance pos (by omega)
      have rest := output_from fast batch policy small (pre ++ [key,x]) tail
        (pos+1+1) (left-x) ys (by simp [whole]) (by simp; omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) success
      rw [issued_step batch pre key x pairs] at rest
      by_cases seen : key ∈ payees pre
      · rw [ite_eq_left seen] at rest
        rw [ite_eq_right (fun h => fresh.mp h seen)]
        exact rest
      · rw [ite_eq_right seen, List.append_assoc] at rest
        rw [ite_eq_left (fresh.mpr seen)]
        exact rest
    · contradiction

private theorem encoded {fast : Bool} {batch policy out : List Word} {control : Word}
    (small : batch.length < 2^32) (ok : payout fast batch policy control = some out) :
    out = encode (grouped batch) := by
  unfold payout at ok
  split at ok
  · exact output_from fast batch policy small [] batch 0 control out rfl rfl rfl ok
  · contradiction

/-- The only successful result is the exact encoding of the mathematical
groups. The length condition keeps the position counter in range. -/
theorem payout_iff (fast : Bool) (batch policy : List Word) (control : Word) (out : List Word)
    (small : batch.length < 2^32) :
    payout fast batch policy control = some out ↔
      Valid batch policy control ∧ out = encode (grouped batch) := by
  constructor
  · intro ok
    exact ⟨(accepted_iff ..).mp (by rw [ok]; rfl), encoded small ok⟩
  · rintro ⟨valid,rfl⟩
    obtain ⟨ys,ok⟩ := Option.isSome_iff_exists.mp ((accepted_iff fast ..).mpr valid)
    rw [ok, encoded small ok]

/-- Model and mathematical specification agree whenever batch offsets fit. -/
theorem payout_eq_expected (fast : Bool) (batch policy : List Word) (control : Word)
    (small : batch.length < 2^32) :
    payout fast batch policy control = expected batch policy control := by
  apply Option.eq_of_eq_some
  intro out
  rw [payout_iff fast batch policy control out small, expected]
  split <;> simp_all [eq_comm]

private theorem distinct (keys : List Word) : keys.eraseDups.Nodup := by
  match keys with
  | [] => exact .nil
  | k :: ks =>
    rw [List.eraseDups_cons]
    exact List.nodup_cons.mpr ⟨by simp, distinct _⟩
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A payment contributes exactly once when its key is present. -/
private theorem add_once (keys : List Word) (unique : keys.Nodup) (k x : Word) (xs : List Word) :
    (keys.map fun j => amount j (k :: x :: xs)).sum =
      (if k ∈ keys then x.toNat else 0) + (keys.map fun j => amount j xs).sum := by
  induction keys with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at unique
    simp only [List.map_cons, List.sum_cons, ih unique.2]
    by_cases eq : k = j
    · subst j
      simp [amount, records, unique.1, Nat.add_assoc]
    · simp [amount, records, eq, Nat.add_left_comm]

private theorem sum_groups (keys : List Word) (unique : keys.Nodup) (batch : List Word)
    (cover : payees batch ⊆ keys) :
    (keys.map fun k => amount k batch).sum = total batch := by
  match batch with
  | [] | [_] => simp [amount, total, records, List.map_const', List.sum_replicate_nat]
  | k :: x :: tail =>
    have parts : k ∈ keys ∧ payees tail ⊆ keys := by
      simpa [payees, records] using cover
    rw [add_once keys unique, ite_eq_left parts.1, sum_groups keys unique tail parts.2]
    rfl

private theorem decode (rows : List (Word × Nat)) (small : ∀ row ∈ rows, row.2 < 2^32) :
    records (encode rows) = rows ∧ (encode rows).length = 2 * rows.length := by
  induction rows with
  | nil => simp [records, encode]
  | cons row rows ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨eq, len⟩ := ih tail
    rw [show encode (row :: rows) = row.1 :: BitVec.ofNat 32 row.2 :: encode rows from rfl,
      records, eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt head]
    simp [len, Nat.mul_succ, Nat.add_assoc]

/-- Successful payloads contain one complete pair per distinct payee.
Decoding yields the full natural sums and preserves the control total. -/
structure Settlement (batch policy : List Word) (control : Word) (out : List Word) : Prop where
  valid : Valid batch policy control
  complete : out.length = 2 * (payees out).length
  exactAmounts : records out = grouped batch
  order : payees out = (payees batch).eraseDups
  unique : (payees out).Nodup
  conserved : total out = control.toNat

theorem settlement {fast : Bool} {batch policy out : List Word} {control : Word}
    (small : batch.length < 2^32) (ok : payout fast batch policy control = some out) :
    Settlement batch policy control out := by
  obtain ⟨valid,rfl⟩ := (payout_iff _ _ _ _ _ small).mp ok
  have ⟨_,_,_,balanced,_⟩ := valid
  have fits : ∀ row ∈ grouped batch, row.2 < 2^32 := by
    intro row mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_of_le_of_lt (amount_le_total k batch) (balanced ▸ control.isLt)
  obtain ⟨eq,len⟩ := decode _ fits
  have keys : payees (encode (grouped batch)) = (payees batch).eraseDups := by
    rw [payees, eq]
    simp [grouped, Function.comp_def]
  refine ⟨valid, ?_, eq, keys, keys ▸ distinct _, ?_⟩
  · rw [len, keys]
    simp [grouped]
  · rw [total, eq]
    simp only [grouped, List.map_map, Function.comp_def]
    exact (sum_groups _ (distinct _) batch (fun _ h => List.mem_eraseDups.mpr h)).trans balanced

/-- Both parsed providers satisfy the same contract on the full plugin
batch range. Validation and grouping work with policies of any length. -/
theorem source_settlement (fast : Bool) :
    ∃ f, Named.embeddedStream (if fast then onceSource else source) "payout" = some f ∧
      ∀ (batch policy : List Word) (control : Word), batch.length ≤ 512 →
        let r := f.run [batch,policy] [control]
        (r.2 ≠ 0 ↔ Valid batch policy control) ∧
          (r.2 ≠ 0 → Settlement batch policy control r.1) := by
  obtain ⟨f,found,run⟩ := source_run fast
  refine ⟨f,found,?_⟩
  intro batch policy control small
  have model := run batch policy control
  have accepted := accepted_iff false batch policy control
  rw [← model] at accepted
  refine ⟨by simpa using accepted, ?_⟩
  intro ok
  apply settlement (fast := false) (by omega)
  rw [← model, ite_eq_left (bne_iff_ne.mpr ok)]

end Natural
end Lorenz.Library.Payout
