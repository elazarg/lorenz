import Lorenz.Plugin.Lookup.Protocol

/-! Each paid lookup reads the key from the original record. The scan stops
at the first missing or interrupted reply, or before an unfunded call. -/
namespace Lorenz.Plugin.Lookup
open Scalar

private theorem queries_prepend (r : Scan (List Word)) (row : List Word) :
    (r.prepend row).queries = r.queries := by
  unfold Scan.prepend
  split <;> rfl

private theorem prepend_done {r : Scan (List Word)} {row ys : List Word} :
    (r.prepend row).result = .done ys ↔ ∃ zs, r.result = .done zs ∧ ys = row ++ zs := by
  unfold Scan.prepend
  cases r.result <;> simp [eq_comm]

variable (s : Spec) (host : Host) (xs : List Word) (calls : Nat)

private theorem rows_bound (n : Nat) :
    (rows s host n xs calls).queries.length ≤ min calls n := by
  induction n generalizing xs calls with
  | zero => simp [rows]
  | succ n ih =>
    cases calls with
    | zero => simp [rows]
    | succ c =>
      simp only [rows]
      split
      · simp
      · simp
      · simp only [Scan.record, queries_prepend, List.length_cons]
        have := ih (xs.drop s.stride) c
        omega

theorem fill_paid : (fill s host xs calls).queries.length ≤ calls := by
  unfold fill
  split
  · exact Nat.le_trans (rows_bound s host xs calls _) (Nat.min_le_left _ _)
  · simp

theorem fill_bounded : (fill s host xs calls).queries.length ≤ s.limit := by
  unfold fill
  split
  · rename_i ok
    exact Nat.le_trans (rows_bound s host xs calls _)
      (Nat.le_trans (Nat.min_le_right _ _) ok.2)
  · simp

theorem fill_conserved : (fill s host xs calls).remaining calls +
    (fill s host xs calls).queries.length = calls :=
  Nat.sub_add_cancel (fill_paid s host xs calls)

variable {s host xs calls} {ys : List Word}

private theorem rows_done {n : Nat}
    (h : (rows s host n xs calls).result = .done ys) :
    ys.length = min xs.length (n * s.stride) ∧
      (rows s host n xs calls).queries.length = n := by
  induction n generalizing xs calls ys with
  | zero => simp [rows] at h; subst ys; simp [rows]
  | succ n ih =>
    cases calls with
    | zero => simp [rows] at h
    | succ c =>
      simp only [rows] at h ⊢
      split at h
      · contradiction
      · contradiction
      · simp only [Scan.record,prepend_done] at h
        obtain ⟨zs,done,rfl⟩ := h
        obtain ⟨len,count⟩ := ih done
        simp only [and_true,Scan.record,queries_prepend,List.length_cons,count,List.length_append,
          List.length_set,List.length_take,len,List.length_drop,Nat.succ_mul]
        omega

theorem fill_valid (h : (fill s host xs calls).result = .done ys) : s.valid xs.length := by
  unfold fill at h
  split at h
  · assumption
  · contradiction

theorem fill_length (h : (fill s host xs calls).result = .done ys) : ys.length = xs.length := by
  have valid := fill_valid h
  rw [fill,ite_eq_left valid] at h
  rw [(rows_done h).1,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid.1),Nat.min_self]

theorem fill_count (h : (fill s host xs calls).result = .done ys) :
    (fill s host xs calls).queries.length = xs.length / s.stride := by
  have valid := fill_valid h
  rw [fill,ite_eq_left valid] at h ⊢
  exact (rows_done h).2

/-- The query determined by the original key in row `i`. -/
def rowQuery (s : Spec) (host : Host) (xs : List Word) (i : Nat) : Query :=
  let key := xs[i * s.stride + s.key]?.getD 0
  ⟨key,host key⟩

private theorem rowQuery_next :
    rowQuery s host xs ∘ Nat.succ = rowQuery s host (xs.drop s.stride) := by
  funext i
  simp [rowQuery,Nat.succ_mul,List.getElem?_drop,Nat.add_left_comm,Nat.add_comm]

private theorem rows_ordered (n : Nat) :
    (rows s host n xs calls).queries <+: (List.range n).map (rowQuery s host xs) := by
  induction n generalizing xs calls with
  | zero => simp [rows]
  | succ n ih =>
    cases calls with
    | zero => simp [rows]
    | succ c =>
      simp only [rows,List.range_succ_eq_map,List.map_cons,List.map_map,rowQuery_next]
      split <;> rename_i reply
      · simp [rowQuery]; exact reply.symm
      · simp [rowQuery]; exact reply.symm
      · obtain ⟨more,eq⟩ := ih (xs := xs.drop s.stride) (calls := c)
        exact ⟨more,by simp [Scan.record,queries_prepend,eq,rowQuery]; exact reply.symm⟩

/-- The trace is a prefix in input order, including any failed query. -/
theorem fill_ordered (s : Spec) (host : Host) (xs : List Word) (calls : Nat) :
    (fill s host xs calls).queries <+:
      (List.range (xs.length / s.stride)).map (rowQuery s host xs) := by
  unfold fill
  split
  · exact rows_ordered _
  · simp

theorem fill_queries (h : (fill s host xs calls).result = .done ys) :
    (fill s host xs calls).queries =
      (List.range (xs.length / s.stride)).map (rowQuery s host xs) :=
  (fill_ordered s host xs calls).eq_of_length (by simp [fill_count h])

/-- A key read never uses the out-of-bounds default. -/
theorem fill_key {i : Nat} (hi : i < (fill s host xs calls).queries.length) :
    ∃ k : i * s.stride + s.key < xs.length,
      (fill s host xs calls).queries[i] =
        ⟨xs[i * s.stride + s.key],host xs[i * s.stride + s.key]⟩ := by
  have order := fill_ordered s host xs calls
  have lt := Nat.lt_of_lt_of_le hi order.length_le
  simp only [List.length_map,List.length_range] at lt
  have bound := Nat.le_trans (Nat.mul_le_mul_right s.stride lt) (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at bound
  have read := s.read
  have k : i * s.stride + s.key < xs.length := by omega
  refine ⟨k,?_⟩
  rw [order.getElem hi,List.getElem_map,List.getElem_range]
  simp [rowQuery,List.getElem?_eq_getElem k]

def AllFound (qs : List Query) : Prop := ∀ q ∈ qs, ∃ v, q.reply = .found v

private theorem AllFound.cons {qs : List Query} (h : AllFound qs) (k v : Word) :
    AllFound (⟨k,.found v⟩ :: qs) :=
  List.forall_mem_cons.mpr ⟨⟨v,rfl⟩,h⟩

private def Trace (n c : Nat) (r : Scan (List Word)) : Prop :=
  match r.result with
  | .done _ => AllFound r.queries
  | .stop .malformed => False
  | .stop .exhausted => r.queries.length = c ∧ c < n ∧ AllFound r.queries
  | .stop .missing => r.queries.getLast?.map Query.reply = some .missing ∧ AllFound r.queries.dropLast
  | .stop .abort => r.queries.getLast?.map Query.reply = some .abort ∧ AllFound r.queries.dropLast

private theorem Trace.cons {n c : Nat} {r : Scan (List Word)} (h : Trace n c r)
    (row : List Word) (k v : Word) :
    Trace (n+1) (c+1) ((r.prepend row).record ⟨k,.found v⟩) := by
  rcases r with ⟨qs,ys|why⟩
  · exact AllFound.cons h k v
  cases why with
  | malformed => contradiction
  | exhausted =>
    obtain ⟨paid,short,ok⟩ := h
    exact ⟨congrArg Nat.succ paid,Nat.succ_lt_succ short,ok.cons k v⟩
  | missing | abort =>
    have ne : qs ≠ [] := by rintro rfl; simp [Trace] at h
    simp only [Trace,Scan.record,Scan.prepend,List.getLast?_cons_of_ne_nil ne,
      List.dropLast_cons_of_ne_nil ne]
    exact ⟨h.1,h.2.cons k v⟩

private theorem rows_trace (n : Nat) : Trace n calls (rows s host n xs calls) := by
  induction n generalizing xs calls with
  | zero => simp [rows,Trace,AllFound]
  | succ n ih =>
    cases calls with
    | zero => simp [rows,Trace,AllFound]
    | succ c =>
      simp only [rows]
      split
      · simp [Trace,AllFound]
      · simp [Trace,AllFound]
      · exact (ih (xs := xs.drop s.stride) (calls := c)).cons _ _ _

theorem fill_malformed (invalid : ¬s.valid xs.length) :
    fill s host xs calls = ⟨[],.stop .malformed⟩ := by simp [fill,invalid]

private theorem fill_trace (valid : s.valid xs.length) :
    Trace (xs.length / s.stride) calls (fill s host xs calls) := by
  rw [fill,ite_eq_left valid]
  exact rows_trace _

theorem fill_malformed_iff :
    (fill s host xs calls).result = .stop .malformed ↔ ¬s.valid xs.length := by
  refine ⟨fun h valid => ?_, fun invalid => by rw [fill_malformed invalid]⟩
  have t := fill_trace (host := host) (calls := calls) valid
  simp [Trace,h] at t

private theorem fill_shape {why : Stop} (h : (fill s host xs calls).result = .stop why)
    (ok : why ≠ .malformed) : s.valid xs.length := by
  by_cases valid : s.valid xs.length
  · exact valid
  · rw [fill_malformed valid] at h
    cases h
    exact False.elim (ok rfl)

theorem fill_found (h : (fill s host xs calls).result = .done ys) :
    AllFound (fill s host xs calls).queries := by
  simpa [Trace,h] using fill_trace (host := host) (calls := calls) (fill_valid h)

theorem fill_exhausted (h : (fill s host xs calls).result = .stop .exhausted) :
    (fill s host xs calls).queries.length = calls ∧ calls < xs.length / s.stride ∧
      AllFound (fill s host xs calls).queries := by
  simpa [Trace,h] using fill_trace (host := host) (calls := calls) (fill_shape h (by decide))

theorem fill_exhausted_lt (h : (fill s host xs calls).result = .stop .exhausted) :
    (fill s host xs calls).queries.length < s.limit := by
  obtain ⟨paid,short,_⟩ := fill_exhausted h
  rw [paid]
  exact Nat.lt_of_lt_of_le short (fill_shape h (by decide)).2

theorem fill_missing (h : (fill s host xs calls).result = .stop .missing) :
    (fill s host xs calls).queries.getLast?.map Query.reply = some .missing ∧
      AllFound (fill s host xs calls).queries.dropLast := by
  simpa [Trace,h] using fill_trace (host := host) (calls := calls) (fill_shape h (by decide))

theorem fill_aborted (h : (fill s host xs calls).result = .stop .abort) :
    (fill s host xs calls).queries.getLast?.map Query.reply = some .abort ∧
      AllFound (fill s host xs calls).queries.dropLast := by
  simpa [Trace,h] using fill_trace (host := host) (calls := calls) (fill_shape h (by decide))

theorem fill_prior_found (s : Spec) (host : Host) (xs : List Word) (calls : Nat) :
    AllFound (fill s host xs calls).queries.dropLast := by
  have prior {qs : List Query} (h : AllFound qs) : AllFound qs.dropLast :=
    fun q mem => h q ((List.dropLast_prefix _).subset mem)
  cases h : (fill s host xs calls).result with
  | done ys => exact prior (fill_found h)
  | stop why =>
    cases why with
    | malformed => simp [fill_malformed (fill_malformed_iff.mp h),AllFound]
    | exhausted => exact prior (fill_exhausted h).2.2
    | missing => exact (fill_missing h).2
    | abort => exact (fill_aborted h).2

private theorem AllFound.last {qs : List Query} {answer : Reply} (h : AllFound qs)
    (last : qs.getLast?.map Query.reply = some answer) : ∃ v, answer = .found v := by
  cases eq : qs.getLast? with
  | none => simp [eq] at last
  | some q =>
    rw [eq,Option.map_some,Option.some.injEq] at last
    exact last ▸ h q (List.mem_of_getLast? eq)

/-- Valid shape, sufficient credit and a value for every key characterize
completion. A successful final query can spend the last credit. -/
theorem fill_success_iff :
    (∃ ys, (fill s host xs calls).result = .done ys) ↔
      s.valid xs.length ∧ xs.length / s.stride ≤ calls ∧
      AllFound ((List.range (xs.length / s.stride)).map (rowQuery s host xs)) := by
  constructor
  · rintro ⟨ys,h⟩
    refine ⟨fill_valid h,?_,?_⟩
    · rw [← fill_count h]; exact fill_paid _ _ _ _
    · rw [← fill_queries h]; exact fill_found h
  · rintro ⟨ok,enough,all⟩
    have found : AllFound (fill s host xs calls).queries :=
      fun q mem => all q ((fill_ordered _ _ _ _).subset mem)
    cases h : (fill s host xs calls).result with
    | done ys => exact ⟨ys,rfl⟩
    | stop why =>
      cases why with
      | malformed => exact False.elim (fill_malformed_iff.mp h ok)
      | exhausted => exact False.elim (Nat.not_lt_of_ge enough (fill_exhausted h).2.1)
      | missing => obtain ⟨v,bad⟩ := found.last (fill_missing h).1; contradiction
      | abort => obtain ⟨v,bad⟩ := found.last (fill_aborted h).1; contradiction

private theorem rows_fields {n : Nat} (size : xs.length = n * s.stride)
    (h : (rows s host n xs calls).result = .done ys) {i : Nat} (hi : i < n) :
    ∃ v, (rowQuery s host xs i).reply = .found v ∧
      ∀ j < s.stride, ys[i*s.stride+j]? =
        if j = s.slot then some v else xs[i*s.stride+j]? := by
  induction n generalizing xs calls ys i with
  | zero => omega
  | succ n ih =>
    cases calls with
    | zero => simp [rows] at h
    | succ c =>
      simp only [rows] at h
      split at h
      · contradiction
      · contradiction
      rename_i v reply
      simp only [Scan.record,prepend_done] at h
      obtain ⟨zs,done,rfl⟩ := h
      rw [Nat.succ_mul] at size
      have row : ((xs.take s.stride).set s.slot v).length = s.stride := by
        rw [List.length_set,List.length_take_of_le (by omega)]
      cases i with
      | zero =>
        refine ⟨v,by simpa only [rowQuery,Nat.zero_mul,Nat.zero_add] using reply,fun j hj => ?_⟩
        rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by omega),List.getElem?_set,
          List.length_take_of_le (by omega),List.getElem?_take,ite_eq_left s.write,ite_eq_left hj]
        simp [eq_comm]
      | succ i =>
        obtain ⟨w,found,fields⟩ := ih (by rw [List.length_drop]; omega) done
          (Nat.lt_of_succ_lt_succ hi)
        refine ⟨w,?_,fun j hj => ?_⟩
        · rw [← rowQuery_next] at found
          exact found
        have shift : (i+1)*s.stride+j = s.stride+(i*s.stride+j) := by rw [Nat.succ_mul]; omega
        rw [shift,List.getElem?_append_right (by omega),row,Nat.add_sub_cancel_left]
        simpa only [List.getElem?_drop] using fields j hj

/-- Only the selected field changes. The lookup uses the original key
even when the key and result occupy the same field. -/
theorem fill_fields (h : (fill s host xs calls).result = .done ys)
    {i : Nat} (hi : i < xs.length / s.stride) :
    ∃ v, (rowQuery s host xs i).reply = .found v ∧
      ∀ j < s.stride, ys[i*s.stride+j]? =
        if j = s.slot then some v else xs[i*s.stride+j]? := by
  have valid := fill_valid h
  rw [fill,ite_eq_left valid] at h
  exact rows_fields (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid.1)).symm h hi

end Lorenz.Plugin.Lookup
