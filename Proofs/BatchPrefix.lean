import Proofs.BatchPrefixRun

/-!
# From staged wire bytes to a balanced report

Both internal publications accept. Reaching the owner requires complete,
canonical input and one adequate allowance for every distinct payee.
The charged events are the two actual transfers and the query trace,
including any failed lookup. All lengths and memory tails are arbitrary.
-/
namespace Lorenz.Library.BatchPrefix
open Plugin Scalar
open Payout.Natural (grouped)

variable (r : Request) (mem : Stale)

theorem unpack_eq :
    unpack r mem = if r.wire.length ≤ 13104 then
      some (Varint.expected r.words r.decode.budget r.calls.toNat (fun _ => true))
    else none := by
  unfold unpack
  split
  · have h := (Varint.checked r.words r.decode.steps r.decode.cells r.decode.frames r.calls
      (stageBytes r.wire mem.bytes) (fun _ => true) (by rw [r.length]; omega)
      (fun _ => bytes_staged r mem.bytes)).1
    rw [r.length] at h
    exact h
  · rfl

private theorem received :
    let o := Varint.expected r.words r.decode.budget r.calls.toNat (fun _ => true)
    receive o = o.sent := by
  simp only [Varint.expected]
  split
  · rw [settle_eq]
    split
    · rfl
    · split <;> rfl
  · rfl

theorem decoded_iff (xs : List Word) :
    (run r mem).decoded = some xs ↔
      Varint.Funded r.wire.length r.decode.budget ∧ 0 < r.calls.toNat ∧
      r.words = Varint.encode xs := by
  simp only [run,runWith,Receipt.decoded,unpack_eq]
  split
  · rw [Option.bind_some,received,Varint.offer_iff,r.length]
  · rename_i large
    simp [Varint.Funded,large]

private theorem unpack_spent :
    ((unpack r mem).map Outcome.spent).getD 0 =
      if (run r mem).decoded.isSome then 1 else 0 := by
  simp only [run,runWith,Receipt.decoded,unpack_eq]
  split
  · rw [Option.bind_some,received]
    rfl
  · rfl

private def decision (xs : List Word) :=
  Allowance.decision xs r.control r.policy.budget r.next.toNat r.lookup (fun _ _ => .accept)

private theorem invoked (xs : List Word) (small : xs.length ≤ 512) :
    query r mem xs = some (decision r xs) ∧
      (decision r xs).spent ≤ r.calls.toNat - 1 ∧ (decision r xs).spent ≤ 257 := by
  obtain ⟨ran,_,_,paid,limit⟩ := Allowance.execute xs r.control r.policy.steps r.policy.cells
    r.policy.frames r.next (stageWords xs mem.words) r.lookup (fun _ _ => .accept)
    (by omega) (fun _ => staged xs mem.words)
  rw [query,ite_eq_left small]
  exact ⟨congrArg Prod.fst ran,Nat.le_trans paid (Nat.le_of_eq r.next_value),limit⟩

/-- Reusing either guest after a larger request cannot change a receipt,
including the queries and any interruption. -/
theorem independent (other : Stale) : run r mem = run r other := by
  have same : query r mem = query r other := by
    funext xs
    by_cases small : xs.length ≤ 512
    · rw [(invoked r mem xs small).1,(invoked r other xs small).1]
    · simp [query,small]
  rw [run,run,runWith,runWith,unpack_eq,unpack_eq,same]

private def Accepted (a : Lookup.Receipt) : Prop :=
  release a = a.publication.sent ∧
    a.publication.spent = if a.publication.sent.isSome then 1 else 0

private theorem delivered (xs : List Word) : Accepted (decision r xs) := by
  simp only [decision,Allowance.decision,Allowance.model]
  split
  · cases Allowance.group xs r.control with
    | none => exact ⟨rfl,rfl⟩
    | some rows =>
      dsimp only
      cases (Lookup.fill Allowance.spec r.lookup rows r.next.toNat).result with
      | stop why => cases why <;> exact ⟨rfl,rfl⟩
      | done ys =>
        dsimp only
        cases Allowance.report ys with
        | none => exact ⟨rfl,rfl⟩
        | some _ =>
          cases (Lookup.fill Allowance.spec r.lookup rows r.next.toNat).remaining r.next.toNat <;>
            exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem query_iff (xs report : List Word) :
    (query r mem xs).bind release = some report ↔
      Allowance.Funded xs.length r.policy.budget ∧ Allowance.Valid xs r.control ∧
        (grouped xs).length + 2 ≤ r.calls.toNat ∧ Allowance.Balances r.lookup (grouped xs) report := by
  by_cases small : xs.length ≤ 512
  · have ok := Allowance.publication_iff r.lookup xs r.control (fun _ _ => .accept)
      r.policy.steps r.policy.cells r.policy.frames r.next (stageWords xs mem.words)
      (by omega) (fun _ => staged xs mem.words) report
    have ran := (invoked r mem xs small).1
    rw [ran,Option.bind_some,(delivered r xs).1]
    rw [query,ite_eq_left small] at ran
    rw [ran,Option.bind_some,r.next_value,
      show (grouped xs).length < r.calls.toNat - 1 ↔ (grouped xs).length + 2 ≤ r.calls.toNat by omega] at ok
    exact ok
  · simp [query,small,Allowance.Funded]

private theorem follows : (run r mem).report = (run r mem).decoded.bind (query r mem) := rfl

theorem both_iff (xs report : List Word) :
    (run r mem).decoded = some xs ∧ (run r mem).sent = some report ↔ Ready r xs report := by
  constructor
  · rintro ⟨raw,sent⟩
    rw [Receipt.sent,follows,raw,Option.bind_some,query_iff] at sent
    obtain ⟨paid,_,canonical⟩ := (decoded_iff r mem xs).mp raw
    exact ⟨paid,canonical,sent⟩
  · rintro ⟨paid,canonical,allowed⟩
    have credit := allowed.2.2.1
    have raw := (decoded_iff r mem xs).mpr ⟨paid,by omega,canonical⟩
    rw [Receipt.sent,follows,raw,Option.bind_some,query_iff]
    exact ⟨rfl,allowed⟩

theorem sent_iff (report : List Word) :
    (run r mem).sent = some report ↔ ∃ xs, Ready r xs report := by
  constructor
  · intro sent
    cases raw : (run r mem).decoded with
    | none => simp [Receipt.sent,follows,raw] at sent
    | some xs => exact ⟨xs,(both_iff r mem xs report).mp ⟨raw,sent⟩⟩
  · rintro ⟨xs,ok⟩
    exact ((both_iff r mem xs report).mpr ok).2

/-- A complete report adds one triple per distinct payee to the audit. -/
theorem Ready.length {req : Request} {xs report : List Word} (ok : Ready req xs report) :
    report.length = 3 * (grouped xs).length ∧ report.length ≤ 768 := by
  have triples (ps : List (Word × Nat)) (out : List Word)
      (h : Allowance.Balances req.lookup ps out) : out.length = 3 * ps.length := by
    induction ps generalizing out with
    | nil => simp [Allowance.Balances] at h; simp [h]
    | cons p ps ih =>
      obtain ⟨key,total⟩ := p
      obtain ⟨_,_,_,tail,_,_,_,balance,rfl⟩ := h
      simp only [List.length_cons,ih tail balance]
      omega
  have size := triples _ _ ok.2.2.2.2.2
  have bound := Allowance.count_le ok.2.2.1.1
  exact ⟨size,by omega⟩

private theorem reported {a : Lookup.Receipt} (ran : (run r mem).report = some a) :
    ∃ xs, (run r mem).decoded = some xs ∧ xs.length ≤ 512 ∧
      a = decision r xs ∧ a.spent ≤ r.calls.toNat - 1 ∧ a.spent ≤ 257 := by
  rw [follows,Option.bind_eq_some_iff] at ran
  obtain ⟨xs,copy,hit⟩ := ran
  by_cases small : xs.length ≤ 512
  · obtain ⟨found,paid,cap⟩ := invoked r mem xs small
    rw [found,Option.some.injEq] at hit
    subst a
    exact ⟨xs,copy,small,rfl,paid,cap⟩
  · simp [query,small] at hit

/-- Count callbacks, not successful replies. An interrupted or missing
query remains in the log, and each private handoff costs one credit. -/
theorem events :
    (run r mem).spent = (if (run r mem).decoded.isSome then 1 else 0) +
      (run r mem).queries.length + (if (run r mem).sent.isSome then 1 else 0) := by
  change ((unpack r mem).map Outcome.spent).getD 0 +
    ((run r mem).report.map Lookup.Receipt.spent).getD 0 = _
  rw [unpack_spent,Receipt.queries,Receipt.sent]
  cases ran : (run r mem).report with
  | none => simp
  | some a =>
    obtain ⟨xs,_,_,rfl,_⟩ := reported r mem ran
    simp only [Option.map_some,Option.getD_some,Option.bind_some,Lookup.Receipt.spent,
      (delivered r xs).1,(delivered r xs).2,Nat.add_assoc]

theorem bounded : (run r mem).spent ≤ r.calls.toNat ∧ (run r mem).spent ≤ 258 := by
  have counted : ((run r mem).raw.map Outcome.spent).getD 0 =
      if (run r mem).decoded.isSome then 1 else 0 := unpack_spent r mem
  simp only [Receipt.spent,counted]
  cases ran : (run r mem).report with
  | none =>
    cases raw : (run r mem).decoded with
    | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some xs => exact ⟨((decoded_iff r mem xs).mp raw).2.1,show 1 ≤ 258 by decide⟩
  | some a =>
    obtain ⟨xs,raw,_,_,paid,limit⟩ := reported r mem ran
    have credit := ((decoded_iff r mem xs).mp raw).2.1
    simp only [raw,Option.isSome_some,ite_true,Option.map_some,Option.getD_some]
    omega

theorem conserved :
    (run r mem).remaining r.calls.toNat + (run r mem).spent = r.calls.toNat :=
  Nat.sub_add_cancel (bounded r mem).1

/-- Before a complete handoff, any visible requests still form a prefix
of the authorized keys, with no repeats. -/
theorem authorized (asked : (run r mem).queries ≠ []) :
    ∃ xs, (run r mem).decoded = some xs ∧ r.words = Varint.encode xs ∧
      Varint.Funded r.wire.length r.decode.budget ∧
      Allowance.Funded xs.length r.policy.budget ∧ Allowance.Valid xs r.control ∧
      (run r mem).queries <+: Allowance.requests r.lookup (grouped xs) ∧
      ((run r mem).queries.map Lookup.Query.key).Nodup ∧
      2 * (run r mem).queries.length ≤ xs.length := by
  cases ran : (run r mem).report with
  | none => simp [Receipt.queries,ran] at asked
  | some a =>
    obtain ⟨xs,raw,_,rfl,_⟩ := reported r mem ran
    obtain ⟨paid,_,canonical⟩ := (decoded_iff r mem xs).mp raw
    have log : (run r mem).queries = (decision r xs).queries := by rw [Receipt.queries,ran]; rfl
    rw [log] at asked
    obtain ⟨allowed,visible⟩ := Allowance.authorized r.lookup xs r.control r.next.toNat
      (fun _ _ => .accept) r.policy.budget
    rw [log]
    exact ⟨xs,raw,canonical,paid,(allowed asked).1,(allowed asked).2,visible⟩

/-- The report stage discloses every distinct key exactly once. The next
stage can use only the original grant less those calls and both transfers. -/
theorem paid (xs report : List Word) (ok : Ready r xs report) :
    (run r mem).queries = Allowance.requests r.lookup (grouped xs) ∧
    (run r mem).spent = (grouped xs).length + 2 ∧
    (run r mem).remaining r.calls.toNat = r.calls.toNat - ((grouped xs).length + 2) := by
  obtain ⟨raw,sent⟩ := (both_iff r mem xs report).mpr ok
  have small := ok.2.2.1.1
  have action := (invoked r mem xs small).1
  have ran : (run r mem).report = some (decision r xs) := by
    rw [follows,raw,Option.bind_some,action]
  have full := sent
  rw [Receipt.sent,ran,Option.bind_some,(delivered r xs).1] at full
  rw [query,ite_eq_left small] at action
  have complete := Allowance.complete_log r.lookup xs r.control (fun _ _ => .accept)
    r.policy.steps r.policy.cells r.policy.frames r.next (stageWords xs mem.words)
    (by omega) (fun _ => staged xs mem.words) action full
  have log : (run r mem).queries = Allowance.requests r.lookup (grouped xs) := by
    rw [Receipt.queries,ran]
    exact complete
  have count : (run r mem).spent = (grouped xs).length + 2 := by
    rw [events,raw,log,sent]
    simp only [Allowance.requests,List.length_map,Option.isSome_some,ite_true]
    omega
  exact ⟨log,count,by rw [Receipt.remaining,count]⟩

end Lorenz.Library.BatchPrefix
