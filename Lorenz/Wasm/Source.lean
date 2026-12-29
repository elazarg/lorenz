import Lorenz.Proof.Client
import Lorenz.Wasm.Search
import Lorenz.Wasm.Validate

/-!
# From checked source to a compiled pool

`Verified` relates a particular parsed pool, optional caller permission,
bytes and machine budget. `deploy` carries this relation through the
optimizer or a single-binary check. A separate kernel-facing entry point
checks source texts and bytes without invoking the pool optimizer.
-/
namespace Lorenz.Wasm.Pool
open Store Named

def Allowed {root} (p : Parsed root) (limits : Option Spending) : Prop :=
  ∀ caps, limits = some caps → Grant.checkLimits p.pool.grants caps = .ok ()

structure Verified {root} (p : Parsed root) (limits : Option Spending)
    (bytes : ByteArray) (limit : Bill) : Prop where
  allowed : Allowed p limits
  honors : p.Honors
  validated : ∃ c : Certificate (spec p.block.code) bytes, c.bill.Fits limit

structure Deployment {root} (p : Parsed root) (req : Request) (limits : Option Spending) where
  solution : Solution (spec p.block.code) req
  verified : Verified p limits solution.best.bytes (req.limit solution.best.bill)

variable {root : Modules.Project} {p : Parsed root} {limits : Option Spending}

private def authorize (p : Parsed root) (limits : Option Spending) :
    Except String { _ok : Unit // Allowed p limits } :=
  match limits with
  | none => .ok ⟨(),by intro _ h; contradiction⟩
  | some caps =>
    match h : Grant.checkLimits p.pool.grants caps with
    | .error e => .error e
    | .ok () => .ok ⟨(),by
      intro other eq
      cases Option.some.inj eq
      exact h⟩

/-- Check grants before inspecting the header or generating proposals.
The supplied functions must return evidence for this exact pool. -/
def deploy (p : Parsed root) (req : Request) (limits : Option Spending)
    (check : Unit → Except String { _msg : String // p.Honors })
    (generate : Unit → Except String (Solution (spec p.block.code) req)) :
    Except String (Deployment p req limits) := do
  let allowed ← authorize p limits
  let header ← check ()
  let s ← generate ()
  return ⟨s,allowed.property,header.property,s.best.checked,s.within⟩

/-- Read the returned address from the decoded image. This implies
successful machine execution even for a denied Lorenz request. -/
theorem Deployment.execute {req} (d : Deployment p req limits) {b : Budget} (abi : InABI b) :
    let s := d.solution
    ∃ ptr left,
      Wasm.execute s.best.bytes (inputs b) (req.limit s.best.bill) = some (ptr,left) ∧
      output s.best.checked.target.image ptr b.cells = .ok (reference p.block.code b) := by
  obtain ⟨ptr,left,exec,_,_,out⟩ := d.solution.run (inputs b)
  exact ⟨ptr,left,exec,by rwa [budget_inputs abi] at out⟩

/-- The chosen machine bill and the host receipt cap hold together. -/
theorem Deployment.reads {req} (d : Deployment p req limits) {b : Budget} (abi : InABI b) :
    let s := d.solution
    ReadsWithin s.best.bytes (req.limit s.best.bill) (req.receiptLimit s.best.receiptBytes)
      b (reference p.block.code b) :=
  receipt_bound d.solution.best.checked d.solution.within d.solution.receiptWithin abi

namespace Verified
variable {bytes : ByteArray} {limit : Bill} (v : Verified p limits bytes limit)
include v

theorem exact_run {b : Budget} (abi : InABI b) :
    run bytes (inputs b) limit = some (reference p.block.code b) := by
  obtain ⟨c,paid⟩ := v.validated
  exact refines c paid abi

theorem goal_iff {g : Verify.Goal} {s : Nat} (abi : InABI (g.budget s)) :
    Delivers bytes limit g s ↔ Verify.Holds p.block.code g s := by
  obtain ⟨c,paid⟩ := v.validated
  exact delivers_iff c paid abi

theorem header {c : Claim} (declared : p.claim = some c) {s : Nat}
    (room : c.budget.cells ≤ s) (abi : InABI (c.goal.budget s)) :
    Delivers bytes limit c.goal s :=
  (v.goal_iff abi).mpr (v.honors c declared s room)

/-- The receipt reports the exact linked charge, admitted run and history.
The original admission law therefore proves full cell and frame refunds. -/
theorem admitted {b : Budget} (abi : InABI b) {r : Receipt}
    (out : run bytes (inputs b) limit = some (some r)) :
    p.block.code.admit sem () b = some ((), r.charge) ∧
    r.trace = p.block.code.history sem observe () b.cells ∧
    let final := r.charge.remaining b
    final.cells = b.cells ∧ final.frames = b.frames ∧ final.steps ≤ b.steps ∧
      (final.steps : Int) + r.charge.steps.net = b.steps := by
  rw [v.exact_run abi, reference, events_eq] at out
  obtain ⟨⟨⟨⟩,u⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj out)
  exact ⟨eq,rfl,p.block.settled b _ eq⟩

/-- The transferred quantity is exactly the source grant. At completion
every granted unit has been spent or returned. -/
theorem settles {b : Budget} (abi : InABI b) {r : Receipt}
    (out : run bytes (inputs b) limit = some (some r)) (tag : String) :
    Ledger.total Ledger.grant tag r.trace = Grant.amountFor tag p.pool.grants ∧
    Ledger.total Ledger.spend tag r.trace + Ledger.total Ledger.returned tag r.trace =
      Grant.amountFor tag p.pool.grants := by
  rw [(v.admitted abi out).2.1, ← p.block.original]
  exact p.pool.settles .original _ tag

/-- Even a zero-sized movement needs a name in the caller's grant list.
Every trace prefix respects the same cap, including returned units. -/
theorem authorized {caps : Spending} (capped : limits = some caps)
    {b : Budget} (abi : InABI b) {r : Receipt}
    (out : run bytes (inputs b) limit = some (some r)) (tag : String) :
    (∀ m, Event.quota tag m ∈ r.trace →
      ∃ cap, caps.lookup tag = some cap ∧ Grant.amountFor tag p.pool.grants ≤ cap) ∧
    (∀ es, es <+: r.trace →
      Ledger.total Ledger.spend tag es + Ledger.total Ledger.returned tag es ≤
        (caps.lookup tag).getD 0) := by
  have allowed := v.allowed caps capped
  rw [(v.admitted abi out).2.1, ← p.block.original]
  exact ⟨fun _ h => p.authorized allowed .original _ h,
    (p.within_limits allowed .original _ tag).2⟩

/-- A fresh validation after changing a provider preserves the same
header when the client's pool tokens agree. The two targets can have
different budgets, internal traces and byte layouts. -/
theorem relink {other} {q : Parsed other} {caps code cost}
    (w : Verified q caps code cost) (same : root.tail = other.tail)
    {c : Claim} (declared : p.claim = some c) {s : Nat}
    (room : c.budget.cells ≤ s) (abi : InABI (c.goal.budget s)) :
    Delivers bytes limit c.goal s ∧ Delivers code cost c.goal s := by
  have claims := (p.relink_sound q same v.honors w.honors).1
  exact ⟨v.header declared room abi, w.header (claims.symm.trans declared) room abi⟩

end Verified

/-- A deployment tied to an explicit, callable header. The header's cell
minimum becomes a machine gate. Its step and frame amounts witness delivery
but do not replace the program's possibly cheaper gates. -/
structure HeaderDeployment {root} (p : Parsed root) (req : Request) (limits : Option Spending) where
  claim : Claim
  declared : p.claim = some claim
  representable : InABI claim.budget
  allowed : Allowed p limits
  honors : p.Honors
  solution : Solution (specFrom p.block.code claim.budget.cells) req

def deployFromHeader (p : Parsed root) (req : Request) (limits : Option Spending)
    (check : Unit → Except String { _msg : String // p.Honors })
    (generate : (start : Nat) → Except String (Solution (specFrom p.block.code start) req)) :
    Except String (HeaderDeployment p req limits) := do
  let allowed ← authorize p limits
  match declared : p.claim with
  | none => throw "--from-header requires a named pool with explicit steps, cells and frames"
  | some claim =>
    if fits : InABI claim.budget then
      let header ← check ()
      let solution ← generate claim.budget.cells
      return ⟨claim,declared,fits,allowed.property,header.property,solution⟩
    else throw "--from-header requires steps, cells and frames to fit unsigned 32-bit arguments"

namespace HeaderDeployment
variable {req : Request} (d : HeaderDeployment p req limits)

def bytes := d.solution.best.bytes

def limit := req.limit d.solution.best.bill

/-- The metered machine returns successfully on both sides of the floor. -/
theorem execute {b : Budget} (abi : InABI b) :
    ∃ ptr left, Wasm.execute d.bytes (inputs b) d.limit = some (ptr,left) ∧
      output d.solution.best.checked.target.image ptr b.cells =
        .ok (referenceFrom p.block.code d.claim.budget.cells b) := by
  obtain ⟨ptr,left,exec,_,_,out⟩ := d.solution.run (inputs b)
  exact ⟨ptr,left,exec,by rwa [budget_inputs abi] at out⟩

theorem denied {b : Budget} (abi : InABI b) (small : b.cells < d.claim.budget.cells) :
    run d.bytes (inputs b) d.limit = some none := by
  rw [bytes,limit,refinesFrom d.solution.best.checked d.solution.within abi,
    referenceFrom,ite_eq_right (Nat.not_le_of_lt small)]

theorem returns_zero {b : Budget} (abi : InABI b) (small : b.cells < d.claim.budget.cells) :
    ∃ left, Wasm.execute d.bytes (inputs b) d.limit = some (0,left) := by
  obtain ⟨ptr,left,exec,out⟩ := d.execute abi
  rw [referenceFrom,ite_eq_right (Nat.not_le_of_lt small),output_denied_iff] at out
  exact ⟨left,out ▸ exec⟩

theorem reads {b : Budget} (abi : InABI b) :
    ReadsWithin d.bytes d.limit (req.receiptLimit d.solution.best.receiptBytes)
      b (referenceFrom p.block.code d.claim.budget.cells b) :=
  receipt_bound_from d.solution.best.checked d.solution.within d.solution.receiptWithin abi

theorem exact_run {b : Budget} (abi : InABI b) (room : d.claim.budget.cells ≤ b.cells) :
    run d.bytes (inputs b) d.limit = some (reference p.block.code b) := by
  rw [bytes,limit,refinesFrom d.solution.best.checked d.solution.within abi,
    referenceFrom,ite_eq_left room]

theorem goal_iff {g : Verify.Goal} {s : Nat} (abi : InABI (g.budget s))
    (room : d.claim.budget.cells ≤ s) :
    Delivers d.bytes d.limit g s ↔ Verify.Holds p.block.code g s :=
  delivers_iff_of_run (d.exact_run abi room)

theorem header {s : Nat} (room : d.claim.budget.cells ≤ s) (fits : s < top) :
    Delivers d.bytes d.limit d.claim.goal s :=
  (d.goal_iff (g := d.claim.goal) (s := s) ⟨d.representable.1,fits,d.representable.2.2⟩ room).mpr
    (d.honors d.claim d.declared s room)

/-- A concrete admission at the declared triple rules out a vacuous
delivery guarantee, even when the cell floor is the largest word. -/
theorem witness :
    InABI d.claim.budget ∧ Delivers d.bytes d.limit d.claim.goal d.claim.budget.cells :=
  ⟨d.representable,d.header (Nat.le_refl _) d.representable.2.1⟩

/-- Both binaries are independently validated against their own linked
program under the same target request and caller permissions. -/
theorem relink {other} {q : Parsed other} (fresh : HeaderDeployment q req limits)
    (same : root.tail = other.tail) {s : Nat} (room : d.claim.budget.cells ≤ s) (fits : s < top) :
    Delivers d.bytes d.limit d.claim.goal s ∧ Delivers fresh.bytes fresh.limit d.claim.goal s := by
  have eq := (p.relink_sound q same d.honors fresh.honors).1
  have claims := Option.some.inj (d.declared.symm.trans (eq.trans fresh.declared))
  exact ⟨d.header room fits,by rw [claims]; exact fresh.header (claims ▸ room) fits⟩

end HeaderDeployment
end Lorenz.Wasm.Pool

namespace Lorenz.Named.Source
open Store Wasm Wasm.Pool

/-- Independently check candidate bytes and their target allowance.
Combine with `checkPool` to also check the caller's chosen header,
permissions and portable observation. -/
def checkWasm (src : Source) (bytes : ByteArray) (limit : Wasm.Bill) : Bool :=
  match src.client? with
  | none => false
  | some x =>
    match partition x.parsed.block.code with
    | .error _ => false
    | .ok t =>
      match validate t bytes with
      | .error _ => false
      | .ok c => decide (c.bill.Fits limit)

variable {src : Source} {caps : Spending} {claim : Claim} {result : Verify.Observation}
    {bytes : ByteArray} {limit : Wasm.Bill}

/-- Both checks select the same graph, parsed root and compiled body.
The source proof fixes the header independently of any generated record. -/
theorem checkWasm_sound (sender : src.checkPool caps claim result = true)
    (binary : src.checkWasm bytes limit = true) :
    ∃ x : src.Client, Guarantees x caps claim result ∧
      compileGraph x.files = .ok x.parsed.block ∧
      Verified x.parsed (some caps) bytes limit := by
  obtain ⟨x,ok⟩ := checkPool_sound sender
  refine ⟨x,ok,x.program,?_,?_,?_⟩
  · intro other eq
    cases Option.some.inj eq
    exact ok.allowed
  · intro c declared
    cases Option.some.inj (ok.header.symm.trans declared)
    exact ok.linked
  · simp only [checkWasm,ok.loaded] at binary
    split at binary <;> try contradiction
    split at binary <;> try contradiction
    exact ⟨_,of_decide_eq_true binary⟩

/-- Every allowed storage size representable by the ABI satisfies the
source claim using the supplied target budget. -/
theorem delivers (sender : src.checkPool caps claim result = true)
    (binary : src.checkWasm bytes limit = true)
    {s : Nat} (room : claim.budget.cells ≤ s) (abi : InABI (claim.goal.budget s)) :
    Delivers bytes limit claim.goal s := by
  obtain ⟨_,ok,_,v⟩ := checkWasm_sound sender binary
  exact v.header ok.header room abi

/-- Across arbitrary conforming procedure substitutions only the portable
observation need survive. Validate the code for the new environment. -/
theorem Guarantees.compiled {x : src.Client} (ok : Guarantees x caps claim result)
    (env : Static.Providers)
    (c : Certificate (spec (x.parsed.block.link env)) bytes) (paid : c.bill.Fits limit)
    {s : Nat} (room : claim.budget.cells ≤ s) (abi : InABI (claim.goal.budget s)) :
    Delivers bytes limit ⟨claim.budget.steps,claim.budget.frames,result,claim.spends⟩ s :=
  (delivers_iff (g := ⟨claim.budget.steps,claim.budget.frames,result,claim.spends⟩)
    c paid abi).mpr (ok.portable env s room)

end Lorenz.Named.Source
