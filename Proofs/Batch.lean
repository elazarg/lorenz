import Proofs.BatchPrefix
import Proofs.BatchAppendWire

/-!
# A compiled batch with a shared allowance of host calls

Each module receives its own effective source grant. The final module
also receives a logical grant for the owning call. Only the unspent
credits can cross a stage boundary. The host stages each actual payload,
declines an offer of refusal locally and compacts an accepted audit.
The snapshot and external sink are synchronous functions. No bound on
the time or storage used by those host functions is assumed.
-/
namespace Lorenz.Library.Batch
open Plugin Scalar
open BatchAppend
open BatchPrefix (Grant stageWords staged)
open Payout.Natural (grouped)

structure Request where
  input : BatchPrefix.Request
  audit : List Word
  transport : Grant
  owner : Grant
  publish : List Word → Bool

structure MemoryState where
  input : BatchPrefix.Stale
  append : Memory.Words

abbrev Reply := Nat × Option Owner.Observation

structure Receipt where
  initial : BatchPrefix.Receipt
  reply : Option Reply

def Receipt.spent (x : Receipt) :=
  x.initial.spent + (x.reply.map BatchAppend.spent).getD 0

def Receipt.sent (x : Receipt) : Option (List Word) :=
  if x.reply.map Prod.fst = some 4 then x.initial.sent else none

def Receipt.audit (x : Receipt) (old : List Word) := old ++ x.sent.getD []

def remaining (r : Request) (p : BatchPrefix.Receipt) : Word :=
  BitVec.ofNat 32 (p.remaining r.input.calls.toNat)

theorem remaining_value (r : Request) (p : BatchPrefix.Receipt) :
    (remaining r p).toNat = r.input.calls.toNat - p.spent := by
  rw [remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  · rfl
  · exact Nat.lt_of_le_of_lt (Nat.sub_le ..) r.input.calls.isLt

/-- The wire lemma guarantees that a left packet carries exactly this
report. A right packet contains the footer alone and has no sink call. -/
def accept (r : Request) (report : List Word) (out : Owner.Observation) :=
  left out && r.publish report

def append (r : Request) (mem : Memory.Words) (p : BatchPrefix.Receipt)
    (report : List Word) : Option Reply :=
  if r.audit.length + report.length ≤ 4096 then
    BatchAppend.invoke r.audit report r.owner.steps r.owner.cells r.owner.frames
      r.transport.steps r.transport.cells r.transport.frames (remaining r p)
      (stageWords report mem) (accept r report)
  else none

def finish (r : Request) (m : MemoryState) (p : BatchPrefix.Receipt) : Receipt :=
  ⟨p,p.sent.bind (append r m.append p)⟩

def run (r : Request) (m : MemoryState) : Receipt :=
  finish r m (BatchPrefix.run r.input m.input)

def bill (r : Request) (n : Nat) :=
  charge r.audit.length n r.owner.budget.cells

def reply (r : Request) (p : BatchPrefix.Receipt) (report : List Word) :=
  expected r.audit report r.owner.budget r.transport.budget
    (r.input.calls.toNat - p.spent) (accept r report)

theorem append_eq (r : Request) (mem : Memory.Words) (p : BatchPrefix.Receipt)
    (report : List Word) :
    append r mem p report =
      if r.audit.length + report.length ≤ 4096 then some (reply r p report) else none := by
  unfold append
  split
  · rename_i h
    rw [BatchAppend.receipt _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun _ => staged _ _), remaining_value]
    rfl
  · rfl

theorem run_eq (r : Request) (m : MemoryState) :
    run r m =
      let p := BatchPrefix.run r.input m.input
      ⟨p,p.sent.bind (fun xs =>
        if r.audit.length + xs.length ≤ 4096 then some (reply r p xs) else none)⟩ := by
  unfold run finish
  simp only [funext (append_eq r m.append (BatchPrefix.run r.input m.input))]

theorem independent (r : Request) (m m' : MemoryState) : run r m = run r m' := by
  rw [run_eq,run_eq,BatchPrefix.independent r.input m.input m'.input]

/-- Every attempted final offer costs one credit, including the one the
host declines locally when it cannot grow the audit. -/
theorem conserved (r : Request) (m : MemoryState) :
    (run r m).spent ≤ r.input.calls.toNat ∧ (run r m).spent ≤ 259 := by
  have h := BatchPrefix.bounded r.input m.input
  rw [run_eq]
  simp only [Receipt.spent]
  cases (BatchPrefix.run r.input m.input).sent
  · simp only [Option.bind_none,Option.map_none,Option.getD_none,Nat.add_zero]; omega
  · rename_i xs
    simp only [Option.bind_some]
    split
    · simp only [Option.map_some,Option.getD_some]
      by_cases one : spent (reply r (BatchPrefix.run r.input m.input) xs) = 1
      · have pos := ((spent_iff ..).mp one).2.2
        omega
      · unfold spent at one ⊢
        split
        · rename_i offer
          exact False.elim (one (ite_eq_left offer))
        · omega
    · simp only [Option.map_none,Option.getD_none,Nat.add_zero]; omega

/-- Sufficient and necessary owner grant for a dense success. Empty
reports skip allocation and still invoke the external sink. -/
def CanWrite (d n : Nat) (b : Budget) : Prop :=
  live d n + grow d n ≤ b.cells ∧ 2 ≤ b.frames ∧
    (if n = 0 then d + 12 else 2*d + 8*n + 12) ≤ b.steps

theorem canWrite_iff (d n : Nat) (b : Budget) :
    CanWrite d n b ↔ (charge d n b.cells).Fits b ∧ fits d n b.cells := by
  rw [paid_iff]
  by_cases fits' : fits d n b.cells
  · simp only [CanWrite,fits] at *
    unfold charge
    split <;> (try split) <;> simp only [Demand.ofGate] at * <;> omega
  · exact iff_of_false (fun h => fits' h.1) (fun h => fits' h.2)

theorem accepted (r : Request) (p : BatchPrefix.Receipt) (report : List Word) :
    (reply r p report).1 = 4 ↔
      Funded report.length r.transport.budget ∧
      0 < r.input.calls.toNat - p.spent ∧
      CanWrite r.audit.length report.length r.owner.budget ∧
      r.publish report = true := by
  rw [canWrite_iff]
  cases host : r.publish report
  · have no : accept r report = fun _ => false := by funext x; simp [accept,host]
    simp only [reply,no,expected,logical]
    split <;> (try split) <;> simp [BatchAppend.settle] <;> split <;> simp
  · have yes : accept r report = left := by funext x; simp [accept,host]
    rw [reply,yes,accept_left_iff]
    grind only

/-- A reviewer can decide this predicate before executing any guest,
given the wire input, policy snapshot, grants and sink behavior. -/
def Delivery (r : Request) (xs report : List Word) : Prop :=
  BatchPrefix.Ready r.input xs report ∧
  r.audit.length + report.length ≤ 4096 ∧
  Funded report.length r.transport.budget ∧
  (grouped xs).length + 3 ≤ r.input.calls.toNat ∧
  CanWrite r.audit.length report.length r.owner.budget ∧
  r.publish report = true

private theorem delivered (r : Request) (m : MemoryState) (report : List Word) :
    (run r m).sent = some report ↔
      let p := BatchPrefix.run r.input m.input
      p.sent = some report ∧ r.audit.length + report.length ≤ 4096 ∧
        (reply r p report).1 = 4 := by
  rw [run_eq]
  simp only [Receipt.sent]
  cases (BatchPrefix.run r.input m.input).sent with
  | none => simp
  | some ys =>
    by_cases h : ys = report
    · subst ys
      by_cases small : r.audit.length + report.length ≤ 4096 <;> simp [small]
    · simp [h]

/-- Both directions cover empty reports. The length of the resulting
audit alone cannot distinguish an empty delivery from a refusal. -/
theorem sent_iff (r : Request) (m : MemoryState) (report : List Word) :
    (run r m).sent = some report ↔ ∃ xs, Delivery r xs report := by
  rw [delivered]
  simp only [BatchPrefix.sent_iff,accepted]
  constructor
  · rintro ⟨⟨xs,ok⟩,room,funded,credit,write,host⟩
    rw [(BatchPrefix.paid _ m.input _ _ ok).2.1] at credit
    exact ⟨xs,ok,room,funded,by omega,write,host⟩
  · rintro ⟨xs,ok,room,funded,credit,write,host⟩
    refine ⟨⟨xs,ok⟩,room,funded,?_,write,host⟩
    rw [(BatchPrefix.paid _ m.input _ _ ok).2.1]
    omega

/-- Acceptance appends exactly the offered words. Every other path
leaves the old audit unchanged, including a declined external offer. -/
theorem audit (r : Request) (m : MemoryState) (report : List Word)
    (h : (run r m).sent = some report) :
    (run r m).audit r.audit = r.audit ++ report := by
  rw [Receipt.audit,h]; rfl

theorem retained (r : Request) (m : MemoryState) (h : (run r m).sent = none) :
    (run r m).audit r.audit = r.audit := by
  simp [Receipt.audit,h]

/-- A host rejection changes the final status, never the charge for
the attempt. A shortage leaves the owner stage uncalled or without
an offer, and the first two stages still count. -/
theorem after_report (r : Request) (m : MemoryState) (xs report : List Word)
    (ok : BatchPrefix.Ready r.input xs report) :
    let k := (grouped xs).length
    let paid := r.audit.length + report.length ≤ 4096 ∧
      Funded report.length r.transport.budget ∧
      (bill r report.length).Fits r.owner.budget ∧ k + 3 ≤ r.input.calls.toNat
    let x := run r m
    x.initial.queries = Allowance.requests r.input.lookup (grouped xs) ∧
    x.spent = if paid then k + 3 else k + 2 := by
  obtain ⟨asked,charged,_⟩ := BatchPrefix.paid r.input m.input xs report ok
  have sent := (BatchPrefix.sent_iff r.input m.input report).mpr ⟨xs,ok⟩
  rw [run_eq]
  simp only [Receipt.spent,sent,Option.bind_some,charged]
  refine ⟨asked,?_⟩
  by_cases room : r.audit.length + report.length ≤ 4096
  · simp only [room,ite_true,true_and,Option.map_some,Option.getD_some]
    have one := spent_iff r.audit report r.owner.budget r.transport.budget
      (r.input.calls.toNat - ((grouped xs).length + 2)) (accept r report)
    have credit : 0 < r.input.calls.toNat - ((grouped xs).length + 2) ↔
        (grouped xs).length + 3 ≤ r.input.calls.toNat := by omega
    unfold reply bill
    rw [charged]
    rw [credit] at one
    split
    · rename_i yes
      rw [one.mpr yes]
    · rename_i no
      have different := mt one.mp no
      unfold spent at different ⊢
      split
      · rename_i h
        exact False.elim (different (ite_eq_left h))
      · rfl
  · simp [room]

theorem on_delivery (r : Request) (m : MemoryState) (xs report : List Word)
    (ok : Delivery r xs report) :
    let x := run r m
    x.sent = some report ∧ x.spent = (grouped xs).length + 3 ∧
      x.audit r.audit = r.audit ++ report := by
  have sent := (sent_iff r m report).mpr ⟨xs,ok⟩
  obtain ⟨valid,room,fund,credits,write,_⟩ := ok
  refine ⟨sent,?_,audit _ _ _ sent⟩
  rw [(after_report r m xs report valid).2,ite_eq_left]
  exact ⟨room,fund,((canWrite_iff ..).mp write).1,credits⟩

end Lorenz.Library.Batch
