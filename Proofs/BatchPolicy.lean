import Proofs.BatchBudget

/-! # A worker parameterized by the policy contract

Each stage sees its own grant. The policy computes the public decision
whenever the grant suffices. Equality of decisions transfers delivery
and conservation to any provider with that law, including denials at
which the input was never staged.
-/
namespace Lorenz.Library.Batch.WithPolicy
open Scalar Payout.Natural
open Plugin (allowance)
open Allowance (Policy)
open BatchPrefix (Grant stageWords staged)
open Named.Next (Within)

variable (p : Policy)

def query (r : BatchPrefix.Request) (m : BatchPrefix.Stale) (xs : List Word) :=
  if xs.length ≤ 512 then
    p.invoke xs r.control r.policy.steps r.policy.cells r.policy.frames
      r.next (stageWords xs m.words) r.lookup (fun _ _ => .accept)
  else none

def run (r : Request) (m : MemoryState) : Receipt :=
  finish r m (BatchPrefix.runWith r.input m.input (query p r.input m.input))

/-- For the receipt proof only, replay the same admission decision on
the original model. A fully paid original grant admits every supported
length. All other inputs and the external credit balance stay fixed.
This grant is never used for costing the selected guest. -/
private def replay (n : Nat) (b : Budget) : Grant :=
  if p.Funded n b then ⟨5530665,2560,1⟩ else ⟨0,0,0⟩

private theorem same_gate (n : Nat) (b : Budget) :
    Allowance.Funded n (replay p n b).budget ↔ p.Funded n b := by
  unfold replay
  split
  · next h =>
    have small := h.1
    have upper := Nat.mul_le_mul small (show 21*n + 48 ≤ 21*512 + 48 by omega)
    have eq : (⟨5530665,2560,1⟩ : Grant).budget = ⟨5530665,2560,1⟩ := rfl
    rw [eq]
    simp only [Allowance.Funded]
    omega
  · next h =>
    have eq : (⟨0,0,0⟩ : Grant).budget = ⟨0,0,0⟩ := rfl
    rw [eq]
    simp only [Allowance.Funded]
    omega

def reference (r : Request) (m : MemoryState) : Request :=
  let n := ((BatchPrefix.run r.input m.input).decoded.getD []).length
  {r with input := {r.input with policy := replay p n r.input.policy.budget}}

theorem reference_funded (r : Request) (m : MemoryState) {xs : List Word}
    (seen : (BatchPrefix.run r.input m.input).decoded = some xs) :
    Allowance.Funded xs.length (reference p r m).input.policy.budget ↔
      p.Funded xs.length r.input.policy.budget := by
  simp only [reference,seen,Option.getD_some,same_gate]

theorem same_receipt (r : Request) (m : MemoryState) :
    run p r m = Batch.run (reference p r m) m := by
  apply congrArg (finish r m)
  let decode := BatchPrefix.unpack r.input m.input
  apply congrArg (BatchPrefix.Receipt.mk decode)
  change (decode.bind BatchPrefix.receive).bind (query p r.input m.input) =
    (decode.bind BatchPrefix.receive).bind
      (BatchPrefix.query {r.input with
        policy := replay p ((decode.bind BatchPrefix.receive).getD []).length r.input.policy.budget} m.input)
  cases decode.bind BatchPrefix.receive with
  | none => simp only [Option.bind_none]
  | some xs =>
    simp only [Option.bind_some,query,BatchPrefix.query,Option.getD_some]
    by_cases h : xs.length ≤ 512
    · have len : xs.length < 2^32 := by omega
      have gate := same_gate p xs.length r.input.policy.budget
      unfold Grant.budget at gate
      simp only [ite_eq_left h,p.receipt _ _ _ _ _ _ _ _ _ len (fun _ => staged xs m.input.words),
        Allowance.receipt _ _ _ _ _ _ _ _ _ len (fun _ => staged xs m.input.words),
        Policy.decision,Allowance.decision,Grant.budget,gate]
      rfl
    · simp only [ite_eq_right h]


/-- The reviewer needs the replacement's rate but no internal code or
knowledge of the grouping algorithm. -/
def Delivery (r : Request) (xs report : List Word) : Prop :=
  Varint.Funded r.input.wire.length r.input.decode.budget ∧
  r.input.words = Varint.encode xs ∧ p.Funded xs.length r.input.policy.budget ∧
  Allowance.Valid xs r.input.control ∧
  Allowance.Balances r.input.lookup (grouped xs) report ∧
  r.audit.length + report.length ≤ 4096 ∧
  BatchAppend.Funded report.length r.transport.budget ∧
  (grouped xs).length + 3 ≤ r.input.calls.toNat ∧
  CanWrite r.audit.length report.length r.owner.budget ∧ r.publish report = true

theorem delivery_iff (r : Request) (m : MemoryState) (xs report : List Word) :
    Batch.Delivery (reference p r m) xs report ↔ Delivery p r xs report := by
  have gate (budget : Varint.Funded r.input.wire.length r.input.decode.budget)
      (bytes : r.input.words = Varint.encode xs) (paid : (grouped xs).length + 2 ≤ r.input.calls.toNat) :
      Allowance.Funded xs.length (reference p r m).input.policy.budget ↔
        p.Funded xs.length r.input.policy.budget := by
    have seen := (BatchPrefix.decoded_iff r.input m.input xs).mpr ⟨budget,by omega,bytes⟩
    exact reference_funded p r m seen
  constructor
  · rintro ⟨⟨a,b,c,d,e,f⟩,g,h,i,j,k⟩
    exact ⟨a,b,(gate a b e).mp c,d,f,g,h,i,j,k⟩
  · rintro ⟨a,b,c,d,f,g,h,i,j,k⟩
    have e : (grouped xs).length + 2 ≤ r.input.calls.toNat := by omega
    exact ⟨⟨a,b,(gate a b e).mpr c,d,e,f⟩,g,h,i,j,k⟩

theorem sent_iff (r : Request) (m : MemoryState) (report : List Word) :
    (run p r m).sent = some report ↔ ∃ xs, Delivery p r xs report := by
  rw [same_receipt,Batch.sent_iff]
  exact exists_congr (fun xs => delivery_iff p r m xs report)

def envelope (b : Nat) : Quotes :=
  {Batch.envelope b with policy := p.rate (maxDecoded b)}

def quotes (r : Request) (x : Receipt) : Quotes :=
  {Batch.quotes r x with
    policy := if x.initial.report.isSome then
      p.code.quote [(x.initial.decoded.getD []).length] [r.input.control] else ⟨0,0,0⟩}

def Monotone : Prop :=
  ∀ {a b : Nat}, a ≤ b → b ≤ 512 → Within (p.rate a) (p.rate b)

/-- Forecast source prices and the shared credit balance even when
the caller underfunds a stage and the request stops early. -/
theorem budget (mono : Monotone p) (r : Request) (m : MemoryState) {b : Nat}
    (wire : r.input.wire.length ≤ b) :
    let x := run p r m
    let q := quotes p r x
    x.spent ≤ min r.input.calls.toNat (maxCalls b) ∧
      q.Covered (envelope p b) ∧ Within q.total (envelope p b).total := by
  rw [same_receipt]
  let s := reference p r m
  have h := Batch.quotes_le s m wire
  have cap : (quotes p r (Batch.run s m)).Covered (envelope p b) := by
    refine ⟨h.1,?_,h.2.2⟩
    simp only [quotes,envelope]
    split
    · rename_i active
      obtain ⟨xs,seen,le⟩ := (lengths s m wire).policy active
      rw [seen,Option.getD_some,p.price]
      exact mono le (Nat.min_le_left ..)
    · simp [Within]
  exact ⟨spent_le s m wire,cap,cap.total⟩

end Lorenz.Library.Batch.WithPolicy
