import Proofs.FrequenciesScan

/-!
# The public contract of two frequency algorithms

Both take fresh event and query arrays. The indexed version builds a
table of counts first. It reserves an extra event-sized buffer, but
each query then needs only one lookup. Admission can differ.
-/
namespace Lorenz.Library.Frequencies
open Plugin Scalar Lorenz.Stream

def indexedPrice (n q : Nat) : Budget := ⟨13*n + 6*q + 19, 2*n + 2*q, 1⟩
def scanPrice (n q : Nat) : Budget := ⟨9*n*q + 12*q + 9, n + 2*q, 1⟩

abbrev Funded (price : Nat → Nat → Budget) (n q : Nat) (b : Budget) : Prop :=
  (n ≤ 8064 ∧ q ≤ 128) ∧ (price n q).steps ≤ b.steps ∧
    (price n q).cells ≤ b.cells ∧ (price n q).frames ≤ b.frames

theorem indexed_quote (n q : Nat) : indexed.quote [n,q] = indexedPrice n q := by
  have a := Histogram.price n
  have b := Gather.price n q
  simp [Entry.quote] at a b
  have width : Histogram.entry.provider.widthAt [n] = n := by omega
  simp [Chain.quote,layout.cut,layout.first,layout.last,width,indexedPrice]
  constructor <;> omega

theorem scan_quote (n q : Nat) : scan.quote [n,q] = scanPrice n q := by
  simp [Entry.quote,Func.costAt,Func.widthAt,layout.steps,layout.width,scanPrice,
    amount,Rates.atLengths,Rates.eval,Polynomial.eval,Rates.weight,Factor.eval,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega

private theorem limits (n q : Nat) :
    Within [n,q] 8064 [8064,128] ↔ n ≤ 8064 ∧ q ≤ 128 := by
  change span [n,q] ≤ 8064 ∧
    (decide (n ≤ 8064) && (decide (q ≤ 128) && true)) = true ↔ _
  simp [span]
  omega

theorem indexed_admitted (n q : Nat) (b : Budget) :
    indexed.admitted [n,q] b = true ↔ Funded indexedPrice n q b := by
  rw [Chain.admitted_iff,layout.limit,layout.caps,limits,indexed_quote]

theorem scan_admitted (n q : Nat) (b : Budget) :
    scan.admitted [n,q] b = true ↔ Funded scanPrice n q b := by
  rw [Entry.admitted,layout.scanLimit,layout.scanCaps,scan_quote]
  simp [limits,Funded]

/-- The gather loop writes the in-range requests in order, even on an
invalid batch. Only the validity flag controls publication. -/
def hits (events indexes : List Word) :=
  indexes.filter fun i => decide (i.toNat < events.length)

theorem all_hits {events indexes : List Word} (ok : valid events indexes = true) :
    hits events indexes = indexes :=
  List.filter_eq_self.mpr (List.all_eq_true.mp ok)

theorem gather_values (events indexes : List Word) (small : events.length < 2^32) :
    Gather.values (Histogram.bins events) indexes = payload events (hits events indexes) := by
  unfold Gather.values payload hits
  induction indexes with
  | nil => rfl
  | cons i indexes ih =>
    by_cases hit : i.toNat < events.length
    · have hi : i.toNat < (Histogram.bins events).length := by simpa
      have eq : ((Histogram.bins events)[i.toNat]'hi).toNat = events.count i := by
        simpa only [Histogram.run] using Histogram.occurrences events small i hit
      have bin : (Histogram.bins events)[i.toNat] = frequency events i := by
        rw [frequency,← eq]
        simp
      simp [bin,hit,ih]
    · simp [hit,ih]

theorem gather_run (events indexes : List Word) (small : events.length < 2^32) :
    indexed.last.provider.run [Histogram.bins events,indexes] [] =
      (payload events (hits events indexes),flag (valid events indexes)) := by
  have agree : Gather.valid (Histogram.bins events) indexes = valid events indexes := by
    rw [Bool.eq_iff_iff,Gather.valid_iff,valid_iff,Histogram.bins_length]
  rw [layout.last,Gather.run,agree,gather_values _ _ small]

def reply (events indexes : List Word) : Publication :=
  if valid events indexes then .offer (payload events indexes) else .invalid

def result (price : Nat → Nat → Budget) (events indexes : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :=
  (if Funded price events.length indexes.length b then reply events indexes else
    Publication.denied).finish calls host

theorem indexed_run (events indexes : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    indexed.run [events,indexes] [] b calls host = result indexedPrice events indexes b calls host := by
  simp only [Chain.run,sizes,List.map_cons,List.map_nil,indexed_admitted,layout.cut,layout.splitAt,
    result]
  split
  · rename_i paid
    have small := Nat.lt_of_le_of_lt paid.1.1 (show 8064 < 2^32 by decide)
    by_cases ok : valid events indexes = true
    · simp [layout.first,Histogram.run,gather_run _ _ small,reply,ok,all_hits ok,flag,
        settle_eq,Publication.finish]
    · simp [layout.first,Histogram.run,gather_run _ _ small,reply,ok,flag,settle_eq,Publication.finish]
  · rfl

theorem scan_run (events indexes : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    scan.run [events,indexes] [] b calls host = result scanPrice events indexes b calls host := by
  simp only [Entry.run,sizes,List.map_cons,List.map_nil,scan_admitted,result]
  split
  · rename_i paid
    have small := Nat.lt_of_le_of_lt paid.1.1 (show 8064 < 2^32 by decide)
    cases ok : valid events indexes <;>
      simp [(rescan _ _ small).1,reply,ok,flag,settle_eq,Publication.finish]
  · rfl

theorem sent_iff (price : Nat → Nat → Budget) (events indexes out : List Word)
    (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (result price events indexes b calls host).sent = some out ↔
      Funded price events.length indexes.length b ∧ (∀ i ∈ indexes, i.toNat < events.length) ∧
      0 < calls ∧ out = payload events indexes := by
  rw [← valid_iff]
  by_cases paid : Funded price events.length indexes.length b
  · rw [result,ite_eq_left paid,and_iff_right paid]
    cases ok : valid events indexes <;> by_cases credit : 0 < calls <;>
      simp [reply,ok,credit,Publication.finish]
    exact eq_comm
  · simp [result,paid,Publication.finish]

/-- The payload contains the natural occurrence count at every original
query position, including repeated positions. A refused call also has
this payload. There is no truncation at the admitted lengths. -/
theorem counts {price : Nat → Nat → Budget} {events indexes out : List Word}
    {b : Budget} {calls : Nat} {host : List Word → Bool}
    (sent : (result price events indexes b calls host).sent = some out) :
    out.map BitVec.toNat = indexes.map (fun i => events.count i) := by
  obtain ⟨paid,_,_,rfl⟩ := (sent_iff ..).mp sent
  rw [payload,List.map_map]
  apply List.map_congr_left
  intro i _
  have small : events.count i < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans List.count_le_length paid.1.1) (by decide)
  simp [frequency,Nat.mod_eq_of_lt small]

/-- Exactly one call credit is consumed for a funded, valid batch with
credit, including an empty query list. No query can spend one separately. -/
theorem calls (price : Nat → Nat → Budget) (events indexes : List Word)
    (b : Budget) (credits : Nat) (host : List Word → Bool) :
    let r := result price events indexes b credits host
    r.spent = (if Funded price events.length indexes.length b ∧ valid events indexes ∧
      0 < credits then 1 else 0) ∧ r.remaining credits + r.spent = credits := by
  by_cases paid : Funded price events.length indexes.length b
  · simp only [result,ite_eq_left paid,and_iff_right paid]
    cases ok : valid events indexes <;> by_cases credit : 0 < credits <;>
      simp [reply,ok,credit,Publication.finish,Outcome.spent,Outcome.remaining] <;> omega
  · simp [result,paid,Publication.finish,Outcome.spent,Outcome.remaining]

/-- The guest statuses agree whenever both gates agree. If just one
gate accepts, status zero distinguishes them even for invalid input. -/
theorem equivalent (events indexes : List Word) (a b : Budget) (credits : Nat)
    (host : List Word → Bool) :
    indexed.run [events,indexes] [] a credits host = scan.run [events,indexes] [] b credits host ↔
      (Funded indexedPrice events.length indexes.length a ↔
       Funded scanPrice events.length indexes.length b) := by
  rw [indexed_run,scan_run]
  have different : (reply events indexes).finish credits host ≠ Publication.denied.finish credits host := by
    cases valid : valid events indexes <;> simp [reply,valid,Publication.finish]
    split <;> simp
  unfold result
  split <;> split <;> rename_i left right
  · exact iff_of_true rfl (iff_of_true left right)
  · exact iff_of_false different (fun h => right (h.mp left))
  · exact iff_of_false different.symm (fun h => left (h.mpr right))
  · exact iff_of_true rfl (iff_of_false left right)

end Lorenz.Library.Frequencies
