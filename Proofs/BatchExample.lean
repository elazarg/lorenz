import Proofs.Batch

/-!
# The owner grant frontier in experiments/review/batch/check.mjs

The effective grants are the quotes at 12 bytes, six decoded words and
six report words. The final call also receives a separate logical grant.
Only that grant changes between attempts. Each guest may reuse memory.
-/
namespace Lorenz.Library.Batch.Example
open Plugin Scalar
open Payout.Natural (grouped)

def snapshot : Lookup.Host := fun k =>
  if k = 501 then .found 3500 else if k = 733 then .found 1200 else
  if k = 0 then .found 1 else if k = 42 then .found 0 else
  if k = 0xffffffff then .found 0xffffffff else .missing

def input : BatchPrefix.Request where
  wire := [245,3,196,19,221,5,176,9,245,3,188,5]
  control := 4400
  calls := 5
  decode := ⟨517,24,1⟩
  policy := ⟨1101,30,1⟩
  lookup := snapshot

def prior : List Word := [777,1,0]
def batch : List Word := [501,2500,733,1200,501,700]
def report : List Word := [501,3200,300,733,1200,0]

def request (fuel space : Word) : Request where
  input := input
  audit := prior
  transport := ⟨188,20,1⟩
  owner := ⟨fuel,space,2⟩
  publish := fun _ => true

theorem quotes (fuel space : Word) :
    Varint.decoder.entry.quote [input.wire.length] = input.decode.budget ∧
    Allowance.pipeline.quote [batch.length] [input.control] = input.policy.budget ∧
    BatchAppend.entry.quote [report.length] = (request fuel space).transport.budget := by
  rw [Varint.price,Allowance.price,BatchAppend.price]
  exact ⟨rfl,rfl,rfl⟩

private theorem groups : grouped batch = [(501,3200),(733,1200)] := by kernel_rfl

theorem ready : BatchPrefix.Ready input batch report := by
  refine ⟨by decide +kernel, by kernel_rfl, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [groups]
    decide
  · rw [groups]
    exact ⟨3500,3200,300,[733,1200,0],rfl,rfl,rfl,⟨1200,1200,0,[],rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- Two private handoffs and two lookups leave one credit for the offer. -/
theorem transfers (m : BatchPrefix.Stale) :
    let p := BatchPrefix.run input m
    p.decoded = some batch ∧ p.sent = some report ∧
    p.queries = [⟨501,.found 3500⟩,⟨733,.found 1200⟩] ∧ p.spent = 4 := by
  obtain ⟨raw,sent⟩ := (BatchPrefix.both_iff input m batch report).mpr ready
  obtain ⟨queries,cost,_⟩ := BatchPrefix.paid input m batch report ready
  rw [groups] at queries cost
  exact ⟨raw,sent,queries,cost⟩

structure Result where
  owner : Option Reply
  spent : Nat
  sent : Option (List Word)
  audit : List Word

def outcome (m : MemoryState) (fuel space : Word) : Result :=
  let r := run (request fuel space) m
  ⟨r.reply,r.spent,r.sent,r.audit prior⟩

/-- Reduce the three compiled invocations to the logical append with
one credit. No guest interpreter runs during the numerical checks. -/
theorem predict (m : MemoryState) (fuel space : Word) :
    outcome m fuel space =
      let r := request fuel space
      let q := BatchAppend.expected prior report r.owner.budget r.transport.budget 1
        (accept r report)
      let sent := if q.1 = 4 then some report else none
      ⟨some q,4 + BatchAppend.spent q,sent,prior ++ sent.getD []⟩ := by
  obtain ⟨_,sent,_,cost⟩ := transfers m.input
  simp only [outcome,run_eq,request,Receipt.spent,Receipt.audit,Receipt.sent,reply,
    sent,cost,Option.bind_some,ite_eq_left (show prior.length + report.length ≤ 4096 by decide),
    Option.map_some,Option.some.injEq]
  rfl

/-- The exact threshold holds for every pair of 32-bit grants. -/
theorem threshold (m : MemoryState) (fuel space : Word) :
    (outcome m fuel space).sent = some report ↔ 66 ≤ fuel.toNat ∧ 20 ≤ space.toNat := by
  change (run (request fuel space) m).sent = some report ↔ _
  rw [sent_iff]
  have grant : CanWrite prior.length report.length (request fuel space).owner.budget ↔
      66 ≤ fuel.toNat ∧ 20 ≤ space.toNat := by
    change (20 ≤ space.toNat ∧ 2 ≤ 2 ∧ 66 ≤ fuel.toNat) ↔ _
    omega
  constructor
  · rintro ⟨_,_,_,_,_,ok,_⟩
    exact grant.mp ok
  · intro ok
    refine ⟨batch,ready,?_,?_,?_,grant.mpr ok,rfl⟩
    · change prior.length + report.length ≤ 4096
      decide
    · change BatchAppend.Funded report.length ⟨188,20,1⟩
      decide
    · rw [groups]
      exact show 2 + 3 ≤ 5 by decide

/-- A right offer retains the old dense destination and gives back
nine steps. A left offer frees the old three cells. Both return the
report owner unchanged and refund both frames. -/
def refused : Owner.Observation :=
  (.pair (.inr (BatchAppend.Pass.buffer prior)) (BatchAppend.Pass.tail report),
    ⟨.ofGate 47 9,.ofGate 11 0,.ofGate 2 2⟩)

def committed : Owner.Observation :=
  (.pair (.inl (BatchAppend.Pass.buffer (prior ++ report))) (BatchAppend.Pass.tail report),
    ⟨.ofGate 66 0,.ofGate 20 3,.ofGate 2 2⟩)

/-- The extra cell enables a second pass. At 20 cells the fifth credit
stays with the caller until all 66 steps are available. -/
theorem frontier (m : MemoryState) :
    outcome m 47 19 = ⟨some (3,some refused),5,none,prior⟩ ∧
    outcome m 47 20 = ⟨some (1,none),4,none,prior⟩ ∧
    outcome m 65 20 = ⟨some (1,none),4,none,prior⟩ ∧
    outcome m 66 20 = ⟨some (4,some committed),5,some report,prior ++ report⟩ := by
  simp only [predict]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Lorenz.Library.Batch.Example
