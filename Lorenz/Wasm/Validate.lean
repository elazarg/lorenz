import Lorenz.Wasm.Pool
import Lorenz.Wasm.Analyze
import Lorenz.Wasm.Certificate

/-!
# Independent translation validation for a pool

The source partition supplies regions of constant admission and anchored
history. Abstractly execute the decoded binary on each region. Recover a
single return pointer and read the actual record at that address. A proof
of identical step counts alone would miss lost refunds and reordered drops.
The validator has no dependency on the optimizer or its decision trees.
-/
namespace Lorenz.Wasm.Pool
open Verify

private def specFor (expected : Budget → Option Receipt) : Spec := fun m env ptr =>
  m.arity = 3 ∧ m.image.extract 0 4 = header ∧
  output m.image ptr (budget env).cells = .ok (expected (budget env))

def spec (p : Program) : Spec := specFor (reference p)

def specFrom (p : Program) (start : Nat) : Spec := specFor (referenceFrom p start)

private def cuts (n : Nat) : List (Range × Bool) :=
  (if 0 < n then [(⟨0,min n top - 1⟩,false)] else []) ++
  (if n < top then [(⟨n,top-1⟩,true)] else [])

private theorem cut (n : Nat) (w : Word) :
    ∃ v ∈ cuts n, v.1.Contains w ∧ (v.2 = true ↔ n ≤ w.toNat) := by
  have fits : w.toNat < top := w.isLt
  by_cases pass : n ≤ w.toNat
  · exact ⟨(⟨n,top-1⟩,true),List.mem_append_right _ (by simp [show n < top by omega]),
      ⟨pass,Nat.le_sub_one_of_lt fits⟩,by simp [pass]⟩
  · refine ⟨(⟨0,min n top-1⟩,false),List.mem_append_left _ ?_,⟨Nat.zero_le _,?_⟩,by simp [pass]⟩
    · simp [show 0 < n by omega]
    · change w.toNat ≤ min n top - 1
      omega

structure Region where
  steps : Range
  cells : Range
  frames : Range
  want : Option Receipt

def Region.domain (box : Region) : Domain
  | 0 => box.steps
  | 1 => box.cells
  | 2 => box.frames
  | _ => .any

def Region.describe (box : Region) :=
  let span := fun r : Range => s!"{r.lo}..{r.hi}"
  s!"steps={span box.steps} cells={span box.cells} frames={span box.frames}"

private def Row.charge (r : Row) := (r.ticket.map Receipt.charge).getD Usage.zero

def Row.regions (r : Row) : List Region :=
  (cuts r.charge.steps.peak).flatMap fun s =>
    (cuts r.charge.frames.peak).map fun f =>
      ⟨s.1,⟨r.lo,r.hi-1⟩,f.1,if s.2 ∧ f.2 then r.ticket else none⟩

private theorem covered {r : Row} (env : Env) (mem : r.contains (budget env).cells) :
    ∃ box ∈ r.regions, box.domain.Models env ∧ box.want = r.result (budget env) := by
  obtain ⟨s,ms,hs,es⟩ := cut r.charge.steps.peak (env 0)
  obtain ⟨f,mf,hf,ef⟩ := cut r.charge.frames.peak (env 2)
  unfold Row.regions
  refine ⟨_,List.mem_flatMap.mpr ⟨s,ms,List.mem_map.mpr ⟨f,mf,rfl⟩⟩,?_,?_⟩
  · intro i
    match i with
    | 0 => exact hs
    | 1 => exact ⟨mem.1,Nat.le_sub_one_of_lt mem.2⟩
    | 2 => exact hf
    | _+3 => exact Range.any_ok _
  · simp only [es,ef,Row.charge,Row.result,budget]
    cases r.ticket <;> simp <;> rfl

private def Valid (m : Module) (box : Region) (k : Cost) :=
  ∀ env, box.domain.Models env → ∃ ptr,
    m.body.eval env m.arity = some ptr ∧ (m.body.spent env m.arity).Le k ∧
    lookup m.image ptr = .ok box.want

private def checkRegion (m : Module) (box : Region) : Except String {k : Cost // Valid m box k} := do
  match h : m.body.analyze box.domain m.arity with
  | none => throw s!"cannot rule out a trap at {box.describe}"
  | some q =>
  match single : q.range.single with
  | none => throw s!"inconclusive: return value varies at {box.describe}"
  | some ptr =>
  match data : lookup m.image ptr with
  | .error e => throw e
  | .ok out =>
    if eq : out = box.want then
      return ⟨q.cost,by
        intro env ok
        obtain ⟨w,hw,within,spent⟩ := Body.analyze_sound h ok
        have same := Range.single_ok within single
        exact ⟨ptr,same ▸ hw,spent,eq ▸ data⟩⟩
    else throw s!"wrong admission, usage or events at {box.describe} (pointer {ptr.toNat})"

private def checkRegions (m : Module) : (xs : List Region) →
    Except String {k : Cost // ∀ r ∈ xs, Valid m r k}
  | [] => return ⟨⟨0,0,0⟩,by simp⟩
  | box :: rest => do
    let here ← checkRegion m box
    let more ← checkRegions m rest
    return ⟨here.val.join more.val,by
      intro r mem env ok
      rcases List.mem_cons.mp mem with rfl | member
      · obtain ⟨w,hw,cost,out⟩ := here.property env ok
        exact ⟨w,hw,cost.left _,out⟩
      · obtain ⟨w,hw,cost,out⟩ := more.property r member env ok
        exact ⟨w,hw,cost.right _,out⟩⟩

private def validateRows {expected : Budget → Option Receipt} (rows : List Row)
    (proof : Covers rows expected) (bytes : ByteArray) :
    Except String (Certificate (specFor expected) bytes) := do
  match read : decode bytes with
  | .error e => throw e
  | .ok m =>
    if abi : m.arity = 3 ∧ m.image.extract 0 4 = header then
      let boxes := rows.flatMap Row.regions
      let k ← checkRegions m boxes
      return ⟨m,read,k.val,by
        intro env
        have endPoint : (budget env).cells < top := (env 1).isLt
        obtain ⟨r,mem,within,agree⟩ := proof _ endPoint
        obtain ⟨box,member,models,want⟩ := covered env within
        have present : box ∈ boxes := List.mem_flatMap.mpr ⟨r,mem,member⟩
        obtain ⟨ptr,hw,cost,hout⟩ := k.property _ present env models
        refine ⟨ptr,hw,cost,abi.1,abi.2,?_⟩
        simp only [output,hout,want,Except.map,agree]⟩
    else throw "expected run(steps, cells, frames) and a Lorenz receipt segment"

def validate {p : Program} (t : Table p 0) (bytes : ByteArray) :
    Except String (Certificate (spec p) bytes) :=
  validateRows t.rows t.covers bytes

/-- Include every input below the floor in validation even though none of
those inputs are evaluated by the source partitioner. -/
def validateFrom {p : Program} {start : Nat} (t : Table p start) (bytes : ByteArray) :
    Except String (Certificate (specFrom p start) bytes) :=
  validateRows t.guarded t.guarded_covers bytes

def inputs (b : Budget) : Env
  | 0 => BitVec.ofNat 32 b.steps
  | 1 => BitVec.ofNat 32 b.cells
  | 2 => BitVec.ofNat 32 b.frames
  | _ => 0

theorem budget_inputs {b : Budget} (h : InABI b) : budget (inputs b) = b := by
  unfold InABI top at h
  simp only [budget,inputs,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.1,
    Nat.mod_eq_of_lt h.2.1,Nat.mod_eq_of_lt h.2.2]

/-- Outer failure is a target error. The inner option records admission.
A successfully compiled refusal can have a nonempty trace. -/
def run (bytes : ByteArray) (env : Env) (limit : Bill) : Option (Option Receipt) := do
  let m ← (decode bytes).toOption
  let (ptr,_) ← execute bytes env limit
  (output m.image ptr (budget env).cells).toOption

/-- A denial has one concrete ABI encoding. A malformed receipt is an error. -/
theorem output_denied_iff {ptr : Word} {image : ByteArray} {cells : Nat} :
    output image ptr cells = .ok none ↔ ptr = 0 := by
  by_cases z : ptr = 0
  · subst ptr; exact iff_of_true rfl rfl
  simp only [output,lookup,z,ite_false,iff_false]
  split <;> simp [Except.map,bind,Except.bind,pure,Except.pure]
  cases Read.receipt.run ⟨image,ptr.toNat⟩ <;> simp

variable {p : Program} {bytes : ByteArray} {limit : Bill}

private theorem refinesFor {expected : Budget → Option Receipt}
    (c : Certificate (specFor expected) bytes) (funded : c.bill.Fits limit)
    {b : Budget} (abi : InABI b) :
    run bytes (inputs b) limit = some (expected b) := by
  obtain ⟨ptr,left,exec,_,_,_,_,result⟩ := c.run (inputs b) limit funded
  rw [budget_inputs abi] at result
  simp [run,c.decoded,exec,budget_inputs abi,result,Except.toOption]

theorem refines (c : Certificate (spec p) bytes) (funded : c.bill.Fits limit)
    {b : Budget} (abi : InABI b) :
    run bytes (inputs b) limit = some (reference p b) :=
  refinesFor c funded abi

theorem refinesFrom {start : Nat} (c : Certificate (specFrom p start) bytes)
    (funded : c.bill.Fits limit) {b : Budget} (abi : InABI b) :
    run bytes (inputs b) limit = some (referenceFrom p start b) :=
  refinesFor c funded abi

theorem Table.allDenied_run_iff (t : Table p 0) (c : Certificate (spec p) bytes)
    (funded : c.bill.Fits limit) :
    t.allDenied = true ↔ ∀ b, InABI b → run bytes (inputs b) limit = some none := by
  rw [t.allDenied_iff]
  exact forall_congr' fun b => forall_congr' fun abi => by simp [refines c funded abi]

def Delivers (bytes : ByteArray) (limit : Bill) (g : Goal) (cells : Nat) :=
  ∃ r, run bytes (inputs (g.budget cells)) limit = some (some r) ∧
    g.accepts (r.trace.filterMap g.observation.channel.buffer?) (Store.Ledger.report r.trace) = true

theorem delivers_iff_of_run {g : Goal} {cells : Nat}
    (exactRun : run bytes (inputs (g.budget cells)) limit = some (reference p (g.budget cells))) :
    Delivers bytes limit g cells ↔ Holds p g cells := by
  rw [Delivers,exactRun,reference_eq,Holds,Prog.admit_iff Store.valid]
  by_cases h : (p.run Store.sem () cells).2.Fits (g.budget cells)
  all_goals
    unfold Goal.budget at h
    simp [Goal.budget,Store.observations,Store.spending,Store.events_eq,h]

/-- Either side can discharge the same delivery obligation. The target
allowance and Lorenz opening credit remain independently quantified. -/
theorem delivers_iff (c : Certificate (spec p) bytes) (funded : c.bill.Fits limit)
    {g : Goal} {cells : Nat} (abi : InABI (g.budget cells)) :
    Delivers bytes limit g cells ↔ Holds p g cells :=
  delivers_iff_of_run (refines c funded abi)

end Lorenz.Wasm.Pool
