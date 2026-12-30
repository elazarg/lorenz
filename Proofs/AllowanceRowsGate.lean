import Proofs.AllowanceRowsBytes
import Lorenz.Plugin.Pipeline.GatePrice
import Lorenz.Plugin.Pipeline.Resume

/-!
# Admission of the record-oriented lookup guest

The exported function has six i32 parameters. Its gate saves the maximum
handoff width in local 6. At 512 input words the lookup reservation hits
its cap, and the selected arm uses two fewer instructions.
-/
namespace Lorenz.Library.Allowance.Records.Gate
open Wasm Plugin

def test : Expr := .bin .lt (.get 6) (.const 768)

def width : Expr := .bin .mul (.const 3) (.bin .div (.get 0) (.const 2))

structure Facts (m : Pipeline.Image) : Prop where
  name : m.gate.exportName = "run"
  count : m.gateCode.length = 64
  readers : m.gate.readers = 1
  arity : m.gate.arity = 6
  saves : m.saves = ⟨[width],[]⟩
  input : Memory.inputTest m.gate = ⟨4,2,1⟩
  conditions : m.gate.steps.conditions = [test]
  small : m.gate.steps.spent (fun _ => 0) = ⟨39,4,1⟩
  large : m.gate.steps.spent (fun _ => 768) = ⟨37,4,1⟩
  cells : m.gate.cells.cost = ⟨9,4,0⟩

def charges (n : Nat) : GateCode.Schedule :=
  if n < 512 then ⟨⟨6,2,1⟩,⟨54,5,1⟩,⟨66,5,1⟩,⟨69,5,1⟩,⟨67,5,1⟩⟩
  else ⟨⟨6,2,1⟩,⟨52,5,1⟩,⟨64,5,1⟩,⟨67,5,1⟩,⟨65,5,1⟩⟩

def saved (n : Word) : Word := 3 * (n / 2)

variable {m : Pipeline.Image}

private theorem path (h : Facts m) (w : Env) (fit : (w 0).toNat ≤ 512) :
    m.gate.steps.spent (store w 6 (saved (w 0))) =
      if (w 0).toNat < 512 then ⟨39,4,1⟩ else ⟨37,4,1⟩ := by
  have small : (saved (w 0)).toNat < 768 ↔ (w 0).toNat < 512 := by
    simp [saved,BitVec.toNat_udiv]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  split
  · rename_i yes
    rw [← h.small]
    apply Expr.spent_congr
    simp [h.conditions, test, Expr.eval, Bin.apply, truth, store, BitVec.lt_def, small, yes]
  · rename_i no
    rw [← h.large]
    apply Expr.spent_congr
    simp [h.conditions, test, Expr.eval, Bin.apply, truth, store, BitVec.lt_def, small, no]

private theorem savedEnv (h : Facts m) (w : Env) :
    Saves.values (m.gate.gateEnv w) m.gate.arity m.saves.all =
      store w 6 (saved (w 0)) := by
  rw [h.saves,h.arity,Plan.gateEnv,h.readers]
  rfl

private theorem paid (h : Facts m) (w : Env) (fit : (w 0).toNat ≤ 512) :
    Pipeline.pricesAt m.gate w m.saves = charges (w 0).toNat := by
  have cells (u : Env) : m.gate.cells.spent u = ⟨9,4,0⟩ :=
    (Expr.spent_of_flat _ _ (by rw [h.cells])).trans h.cells
  have early : Saves.values w 6 [width] = store w 6 (saved (w 0)) := rfl
  have cost : Saves.spent w 6 [width] = ⟨6,3,0⟩ := rfl
  simp only [Pipeline.pricesAt, h.input, h.saves, Plan.gateEnv, h.readers, Nat.le_refl,
    ite_true, h.arity, early, cost, path h w fit, cells, charges]
  split <;> rfl

def fee (n : Nat) (steps cells frames : Word) : Cost :=
  let s := charges n
  if ¬ n ≤ 512 then ⟨6,2,1⟩
  else if steps.toNat < (32*(n/2) + 80)*(n/2) + 37 + 4 * min 256 (n/2) then s.steps
  else if cells.toNat < n + 6*(n/2) then s.cells
  else if frames = 0 then s.frames
  else s.admitted

private theorem byCertificate (a : Pipeline.Certificate pipeline bytes {} (some spec)) (h : Facts a.image)
    (n control steps cells frames calls : Word) :
    let vs := [n,steps,cells,frames,calls,control]
    let allowed := pipeline.admitted [n.toNat] [control] (allowance steps cells frames)
    let out := store (Scalar.values vs) 6 (saved n)
    Prefix.invokeWrapper bytes "run" 64 vs =
      some (if allowed then .next out [] else .returned 0,fee n.toNat steps cells frames) := by
  obtain ⟨_,_,_,_,limit,caps,readers,params,_⟩ := signature
  have count : [n.toNat].length = pipeline.readers := readers.symm
  have arity : [control].length = pipeline.params := params.symm
  have len : span [n.toNat] < 2^32 := by simpa [span] using n.isLt
  have args : arguments [n.toNat] [control] steps cells frames calls =
      [n,steps,cells,frames,calls,control] := by simp [arguments]
  have hit := a.admission _ _ steps cells frames calls len count arity
  have charge := a.paid _ _ steps cells frames calls len count arity
  dsimp only at hit charge ⊢
  rw [h.name,h.count,args,savedEnv h] at hit
  rw [args,price,limit,caps] at charge
  simp only [Within,span,List.foldr_cons,List.foldr_nil,Nat.max_zero,Caps.allows_nil,and_true]
    at charge
  have zero : Scalar.values [n,steps,cells,frames,calls,control] 0 = n := rfl
  rw [zero] at hit
  refine hit.trans ?_
  rw [show a.image.saves = a.saves from rfl,charge,fee]
  by_cases good : n.toNat ≤ 512
  · have paidAt := paid h (Scalar.values [n,steps,cells,frames,calls,control]) good
    rw [zero] at paidAt
    rw [show a.saves = a.image.saves from rfl,paidAt]
    simp only [ite_eq_right (not_not_intro good)]
  · simp only [ite_eq_left good,Pipeline.pricesAt,h.input]
    rfl

theorem facts : Facts plan := by
  constructor
  kernel_rfls

/-- Every combination of six unsigned words, including grants too small
for a valid length and lengths too large to reach either price test. -/
theorem admission (n control steps cells frames calls : Word) :
    let vs := [n,steps,cells,frames,calls,control]
    let allowed := pipeline.admitted [n.toNat] [control] (allowance steps cells frames)
    let out := store (Scalar.values vs) 6 (saved n)
    Prefix.invokeWrapper bytes "run" 64 vs =
      some (if allowed then .next out [] else .returned 0,fee n.toNat steps cells frames) :=
  byCertificate certificate facts n control steps cells frames calls

/-- The typed host and all guest memory enter the proof only in the
continuation. The continuation may trap or refuse to publish. -/
theorem dispatch (n control steps cells frames calls : Word)
    (mem : Memory.Words) (queries : Lookup.Host) (host : Delivery.Host) (mask : Pipeline.Watch) :
    let result := Prefix.invokeWrapper bytes "run" 64 [n,steps,cells,frames,calls,control]
    Pipeline.resume Lookup.denied
        (fun w => Lookup.execute spec {} plan.route plan.middle w mem queries host mask) result =
      Lookup.invoke spec {} plan bytes mem [n] steps cells frames calls [control] queries host mask := by
  obtain ⟨_,_,_,_,_,_,readers,params,_⟩ := signature
  have run := certificate.resume_lookup [n] [control] steps cells frames calls mem queries host mask
    readers.symm params.symm
  dsimp only at run
  rw [facts.name,facts.count] at run
  exact run

theorem denied (n control steps cells frames calls : Word)
    (mem : Memory.Words) (queries : Lookup.Host) (host : Delivery.Host) (mask : Pipeline.Watch)
    (stop : pipeline.admitted [n.toNat] [control] (allowance steps cells frames) = false) :
    Lookup.invoke spec {} plan bytes mem [n] steps cells frames calls [control] queries host mask =
      (some Lookup.denied,fee n.toNat steps cells frames) := by
  rw [← dispatch,admission]
  simp only [stop,Bool.false_eq_true,ite_false]
  rfl

end Lorenz.Library.Allowance.Records.Gate
