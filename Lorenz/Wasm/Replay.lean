import Lorenz.Wasm.Source

/-!
# Checking fixed bytes for an explicit pool header

A receipt budget is a separate input to the proof. The header supplies
the lower storage limit. Neither the optimizer nor its choice of policy
or target costs is an assumption of this check.
-/

namespace Lorenz.Named.Source
open Store Wasm Wasm.Pool

/-- Check just the binary side of the contract. Combine with `checkPool`
to prove that the header holds and the caller authorizes the grants. -/
def checkWasmFromHeader (src : Source) (bytes : ByteArray) (limit : Wasm.Bill)
    (cap : Nat) : Bool :=
  match src.client? with
  | none => false
  | some x =>
    match x.parsed.claim with
    | none => false
    | some claim =>
      decide (InABI claim.budget) &&
      match partitionFrom x.parsed.block.code claim.budget.cells with
      | .error _ => false
      | .ok t =>
        match validateFrom t bytes with
        | .error _ => false
        | .ok c => decide (c.bill.Fits limit ∧ c.reads.bytes ≤ cap)

variable {src : Source} {caps : Spending} {claim : Claim} {result : Verify.Observation}
    {bytes : ByteArray} {limit : Wasm.Bill} {cap : Nat}

/-- The verified calls, trace, source, header and receipt budget all
refer to the same bytes and the same resolution of the source texts. -/
structure HeaderReplay (x : src.Client) (caps : Spending) (claim : Claim)
    (result : Verify.Observation) (bytes : ByteArray) (limit : Wasm.Bill) (cap : Nat)
    : Prop extends Guarantees x caps claim result where
  callable : InABI claim.budget
  validated : ∃ c : Certificate (specFrom x.parsed.block.code claim.budget.cells) bytes,
    c.bill.Fits limit ∧ c.reads.bytes ≤ cap

theorem checkWasmFromHeader_sound (sender : src.checkPool caps claim result = true)
    (binary : src.checkWasmFromHeader bytes limit cap = true) :
    ∃ x : src.Client, HeaderReplay x caps claim result bytes limit cap := by
  obtain ⟨x,ok⟩ := checkPool_sound sender
  simp only [checkWasmFromHeader,ok.loaded,ok.header,Bool.and_eq_true,decide_eq_true_eq] at binary
  obtain ⟨abi,valid⟩ := binary
  refine ⟨x,ok,abi,?_⟩
  split at valid <;> try contradiction
  split at valid <;> try contradiction
  exact ⟨_,of_decide_eq_true valid⟩

namespace HeaderReplay
variable {x : src.Client} (h : HeaderReplay x caps claim result bytes limit cap)
include h

theorem run_eq {b : Budget} (abi : InABI b) :
    run bytes (Wasm.Pool.inputs b) limit = some (referenceFrom x.parsed.block.code claim.budget.cells b) := by
  obtain ⟨c,paid,_⟩ := h.validated
  exact refinesFrom c paid abi

theorem reads {b : Budget} (abi : InABI b) :
    ReadsWithin bytes limit cap b (referenceFrom x.parsed.block.code claim.budget.cells b) := by
  obtain ⟨c,paid,host⟩ := h.validated
  exact receipt_bound_from c paid host abi

theorem denied {b : Budget} (abi : InABI b) (small : b.cells < claim.budget.cells) :
    run bytes (Wasm.Pool.inputs b) limit = some none := by
  rw [h.run_eq abi,referenceFrom,ite_eq_right (Nat.not_le_of_lt small)]

theorem exact_run {b : Budget} (abi : InABI b) (room : claim.budget.cells ≤ b.cells) :
    run bytes (Wasm.Pool.inputs b) limit = some (reference x.parsed.block.code b) := by
  rw [h.run_eq abi,referenceFrom,ite_eq_left room]

theorem headerAt {s : Nat} (room : claim.budget.cells ≤ s) (fits : s < top) :
    Delivers bytes limit claim.goal s := by
  have abi : InABI (claim.goal.budget s) := ⟨h.callable.1,fits,h.callable.2.2⟩
  exact (delivers_iff_of_run (h.exact_run abi room)).mpr (h.linked s room)

theorem witness : Delivers bytes limit claim.goal claim.budget.cells :=
  h.headerAt (Nat.le_refl _) h.callable.2.1

end HeaderReplay
end Lorenz.Named.Source
