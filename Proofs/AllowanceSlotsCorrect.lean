import Proofs.AllowanceSlotsModel

/-!
# Running totals for the first two payees

Read each occupied slot as its current balance plus the contributions still
to come. Under this interpretation a slot update leaves the output unchanged,
and a first visit appends exactly the triple used by the grouping model.
-/
namespace Lorenz.Library.Allowance.Slots
open Lorenz.Stream.Fold Scalar Payout.Batch
open Records (fields pos)

private abbrev Payment := Word × Word

private theorem advance (i : Nat) (room : (i+1)*2 < 2^32) :
    pos (i+1) = pos i + 1 + 1 := by
  unfold pos
  rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  simp [BitVec.ofNat_add_ofNat, Nat.succ_mul, Nat.add_assoc]

/-- Every earlier payment lies in the prefix ending at the current ordinal.
For a new key, the remaining records therefore contain its entire total. -/
private theorem earlier (k : Word) (xs : List Payment) (j i : Nat)
    (fit : (i + xs.length)*2 < 2^32) :
    let seen := (xs.take (j-i)).map Prod.fst
    (firstAt k (pos j) (pos i) (xs.flatMap fields) = true ↔ k ∉ seen) ∧
    (k ∉ seen → amount k (xs.flatMap fields) = amount k ((xs.drop (j-i)).flatMap fields)) := by
  induction xs generalizing i with
  | nil => simp [firstAt]
  | cons p xs ih =>
    rw [List.length_cons] at fit
    have next := advance i (by omega)
    have lt : pos i < pos j ↔ i < j := by
      rw [pos, pos, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨fresh,total⟩ := ih (i+1) (by omega)
    simp only [List.flatMap_cons,fields,List.cons_append,List.nil_append,firstAt,← next,
      Bool.and_eq_true,fresh,lt]
    by_cases h : i < j
    · rw [show j-i = j-(i+1)+1 by omega]
      simp [h,amount]
      intro ne absent
      rw [ite_eq_right ne,BitVec.zero_add,total (by simpa using absent)]
    · simp [h,show j-i = 0 by omega,show j-(i+1) = 0 by omega,fields]

/-- With only one key so far both registers name the same slot. After the
second distinct key arrives the remaining triples need no special shape. -/
private inductive Ready : List Word → State → Prop where
  | empty (l a b : Word) : Ready [] ⟨l,a,b,[]⟩
  | one {seen : List Word} {l a u : Word} (ha : a ∈ seen) (only : ∀ k ∈ seen, k = a) :
    Ready seen ⟨l,a,a,[a,u,0]⟩
  | two {seen : List Word} {l a b u v : Word} {rest : List Word}
      (ha : a ∈ seen) (hb : b ∈ seen) (diff : b ≠ a) :
    Ready seen ⟨l,a,b,a :: u :: 0 :: b :: v :: 0 :: rest⟩

private def filled (xs : List Word) : List Word → List Word
  | [a,u,z] => [a,u + amount a xs,z]
  | a :: u :: z :: b :: v :: w :: rest =>
    a :: (u + amount a xs) :: z :: b :: (v + amount b xs) :: w :: rest
  | out => out

private theorem filled_nil (out : List Word) : filled [] out = out := by
  unfold filled
  split <;> simp [amount]

private theorem record_filled (batch tail : List Word) (k x l : Word) (j : Nat)
    {s : State} {seen : List Word} (ready : Ready seen s) (len : j = seen.length)
    (fresh : firstAt k (pos j) 0#32 batch = true ↔ k ∉ seen)
    (total : k ∉ seen → amount k batch = x + amount k tail) :
    let r := record batch {s with left := l} j k x
    r.left = l ∧ Ready (seen ++ [k]) r ∧
    filled tail r.out = filled (k :: x :: tail) s.out ++
      (if firstAt k (pos j) 0#32 batch then [k,amount k batch,0] else []) := by
  cases ready with
  | empty =>
    simp only [List.length_nil] at len
    subst j
    simp [record,filled,fresh,total]
    exact .one (by simp) (by simp)
  | @one seen _ a u ha only =>
    have later : j ≠ 0 := by rw [len]; exact Nat.ne_of_gt (List.length_pos_of_mem ha)
    by_cases hit : k = a
    · subst k
      simp [record,later,fresh,ha,filled,addAt,amount,BitVec.add_assoc]
      exact .one (by simp [ha]) (by simp; exact fun k h => h.elim (only k) id)
    · have new : k ∉ seen := fun mem => hit (only k mem)
      simp [record,later,fresh,new,hit,Ne.symm hit,filled,amount,total new]
      exact .two (by simp [ha]) (by simp) hit
  | @two seen _ a b u v rest ha hb diff =>
    have later : j ≠ 0 := by rw [len]; exact Nat.ne_of_gt (List.length_pos_of_mem ha)
    by_cases first : k = a
    · subst k
      simp [record,later,fresh,ha,filled,addAt,amount,diff,BitVec.add_assoc]
      exact .two (by simp [ha]) (by simp [hb]) diff
    by_cases second : k = b
    · subst k
      simp [record,later,fresh,hb,filled,addAt,amount,diff,Ne.symm diff,BitVec.add_assoc]
      exact .two (by simp [ha]) (by simp [hb]) diff
    cases own : firstAt k (pos j) 0#32 batch <;>
      simp [record,later,first,second,diff,own,filled,amount,Ne.symm first,Ne.symm second] <;>
      exact .two (by simp [ha]) (by simp [hb]) diff

private theorem settle_from (batch : List Word) (fit : batch.length < 2^32)
    (xs pre : List Payment) (s : State) (packed : batch = (pre ++ xs).flatMap fields)
    (ready : Ready (pre.map Prod.fst) s) :
    settle (foldRows (step batch) pre.length s xs) =
      (groupFrom batch (pos pre.length) s.left (xs.flatMap fields)).map
        (filled (xs.flatMap fields) s.out ++ ·) := by
  induction xs generalizing pre s with
  | nil =>
    by_cases paid : s.left = 0#32 <;> simp [foldRows,settle,groupFrom,filled_nil,paid]
  | cons row xs ih =>
    obtain ⟨k,x⟩ := row
    have room : (0 + (pre ++ (k,x)::xs).length)*2 < 2^32 := by
      rw [packed] at fit
      simp [List.length_flatMap,fields,List.map_const',List.sum_replicate_nat] at fit ⊢
      omega
    obtain ⟨fresh,total⟩ := earlier k (pre ++ (k,x)::xs) pre.length 0 room
    simp only [Nat.sub_zero,List.take_left,List.drop_left,← packed] at fresh total
    simp only [List.flatMap_cons,fields,List.cons_append,List.nil_append,amount,
      ite_true] at total
    have next := advance pre.length (by simp at room; omega)
    simp only [foldRows,step,List.flatMap_cons,fields,List.cons_append,List.nil_append,groupFrom]
    split
    · obtain ⟨debit,shape,output⟩ := record_filled batch (xs.flatMap fields) k x (s.left-x)
        pre.length ready (by simp) fresh total
      let t := record batch {s with left := s.left-x} pre.length k x
      have rest := ih (pre ++ [(k,x)]) t (by simp [packed]) (by simpa using shape)
      simp only [List.length_append,List.length_cons,List.length_nil,next,t,debit,output] at rest
      simp only [Bool.false_eq_true,ite_false,rest]
      cases firstAt k (pos pre.length) 0 batch <;> simp [Function.comp_def]
    · simp [settle]

/-- On a complete batch, updating the first two totals in place agrees with
grouping by first occurrence. Both reject a bad payment or control total. -/
theorem correct (batch : List Word) (control : Word) (xs : List (Word × Word))
    (packed : batch = xs.flatMap Records.fields) (fit : batch.length < 2^32) :
    settle (foldRows (step batch) 0 (initial control) xs) = group batch control := by
  have result := settle_from batch fit xs [] (initial control) packed (.empty _ _ _)
  rw [← packed] at result
  simpa [group,initial,filled,pos] using result

end Lorenz.Library.Allowance.Slots
