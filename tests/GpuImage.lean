import Lean.Elab.Command
import Lean.Util.CollectAxioms
import GpuProof

/-!
# Replaying the compiled ELF reader in the kernel

Array indexing reduces to list indexing in the kernel. For a small linked
fixture, repeated reads would traverse the same list prefixes thousands
of times. Pack the bytes little-endian once and project each octet with
a shift. Equality checks length as well as the number so high zero bytes
remain significant. These substitutions apply only while proving the
example. Run with `python3 -B tests/gpu_solver.py --kernel`.
The production reader keeps its ordinary array implementation.
-/

namespace Lorenz.Gpu.Elf.KernelReplay

def pack (xs : List UInt8) := xs.foldr (fun c v => c.toNat + 256*v) 0

def byte (b : ByteArray) (i : Nat) (_ : i < b.size) : UInt8 :=
  UInt8.ofNat (pack b.data.toList >>> (8*i))

def slice (b : ByteArray) (i j : Nat) : ByteArray :=
  ⟨((List.range (min j b.size - i)).map fun n =>
    UInt8.ofNat (pack b.data.toList >>> (8*(i+n)))).toArray⟩

def same (a b : ByteArray) : Bool :=
  a.size == b.size && pack a.data.toList == pack b.data.toList

theorem packed_get (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    UInt8.ofNat (pack xs >>> (8*i)) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a l ih =>
    have lt : a.toNat < 256 := a.toNat_lt
    have step : pack (a::l) = a.toNat + 256 * pack l := rfl
    rw [step]
    cases i with
    | zero =>
      rw [List.getElem_cons_zero, Nat.mul_zero, Nat.shiftRight_zero]
      apply UInt8.toNat_inj.mp
      change (a.toNat + 256 * pack l) % 256 = a.toNat
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    | succ i =>
      rw [List.getElem_cons_succ, Nat.mul_succ, Nat.add_comm (8*i),
        Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8]
      change UInt8.ofNat (((a.toNat+256*pack l)/256) >>> (8*i)) = _
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt lt, Nat.zero_add]
      exact ih i _

theorem byte_ok (b : ByteArray) (i : Nat) (h : i < b.size) : byte b i h = b[i] := by
  cases b
  exact packed_get _ i h

theorem slice_ok (b : ByteArray) (i j : Nat) : slice b i j = b.extract i j := by
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract]
    change (List.map _ (List.range _)).length = _
    simp
  · intro k h h'
    rw [ByteArray.getElem_extract h']
    have x : i+k < b.size := by
      rw [ByteArray.size_extract] at h'
      omega
    let g := fun n => UInt8.ofNat (pack b.data.toList >>> (8*(i+n)))
    have y : k < ((List.range (min j b.size - i)).map g).length := h
    change ((List.range (min j b.size - i)).map g)[k]'y = _
    rw [List.getElem_map,List.getElem_range]
    exact byte_ok _ _ x

theorem same_ok (a b : ByteArray) : same a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [same, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨size,e⟩
    apply ByteArray.ext_getElem size
    intro i h h'
    rw [← byte_ok a i h, ← byte_ok b i h']
    simp [byte,e]
  · rintro rfl
    exact ⟨rfl,rfl⟩

structure Access where
  elem : GetElem ByteArray Nat UInt8 fun b i => i < b.size
  compareBytes : BEq ByteArray
  extract : ByteArray → Nat → Nat → ByteArray

def slow : Access := ⟨inferInstance,inferInstance,ByteArray.extract⟩
def quick : Access := ⟨⟨byte⟩,⟨same⟩,slice⟩

theorem correct : quick = slow := by
  have b : byte = fun (b : ByteArray) (i : Nat) h => b[i]'h := by funext b i h; exact byte_ok _ _ _
  have s : same = fun a b => a == b := by funext a b; exact same_ok _ _
  have e : slice = ByteArray.extract := by funext a i j; exact slice_ok _ _ _
  unfold quick
  rw [b,s,e]
  rfl

open Lean

/-- Abstract the three byte operations out of the installed decoder.
Only the definitions reaching one of those operations need expansion.
The kernel checks `unwrap` by definitional equality, so this elaborator
has no authority to change the decoder. -/
private def transform (env : Environment) (x : Expr) :
    Nat → Name → NameMap Expr → NameMap Expr
  | 0,_,seen => seen
  | fuel+1,name,seen => Id.run do
    if seen.contains name then return seen
    let mut seen := seen
    if name == ``ByteArray.instGetElemNatUInt8LtSize then
      return seen.insert name (mkApp (mkConst ``Access.elem) x)
    if name == ``ByteArray.instBEq then
      return seen.insert name (mkApp (mkConst ``Access.compareBytes) x)
    if name == ``ByteArray.extract then
      return seen.insert name (mkApp (mkConst ``Access.extract) x)
    if !(`Lorenz.Gpu).isPrefixOf (privateToUserName name) then return seen
    let some (.defnInfo d) := env.find? name | return seen
    unless d.levelParams.isEmpty do return seen
    seen := seen.insert name (mkConst name)
    for k in d.value.getUsedConstants do
      seen := transform env x fuel k seen
    let body := d.value.replace fun e =>
      match e with
      | .const n [] => seen.find? n
      | _ => none
    if body == d.value then return seen
    return seen.insert name body

elab "elf_decoder_with_access%" : term => do
  Meta.withLocalDeclD `access (mkConst ``Access) fun x => do
    let transformed := transform (← getEnv) x 128 ``Lorenz.Gpu.Elf.decode {}
    let some body := transformed.find? ``Lorenz.Gpu.Elf.decode | throwError "failed to unfold decoder"
    Meta.mkLambdaFVars #[x] body

noncomputable def run : Access → ByteArray → Except String Elf.Image := elf_decoder_with_access%

theorem unwrap : run slow = Elf.decode := by rfl

theorem equivalent : run quick = Elf.decode := correct ▸ unwrap

end Lorenz.Gpu.Elf.KernelReplay

namespace GpuProof
open Lorenz Lorenz.Gpu Lorenz.Gpu.Launch

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

open Lean in
elab "kernel_fixture%" : term => do
  let some path ← IO.getEnv "LORENZ_TEST_HSACO"
    | throwError "expected a generated test object in LORENZ_TEST_HSACO"
  let file : System.FilePath := path
  let stat ← file.metadata
  unless stat.type == .file && stat.byteSize ≤ 16384 do
    throwError "expected a regular ELF fixture of at most 16 KiB"
  let b ← IO.FS.withFile file .read fun h => h.read 16385
  unless b.size == stat.byteSize.toNat do throwError "incomplete ELF fixture"
  return mkApp (mkConst ``ByteArray.mk) (toExpr b.data)

def image := kernel_fixture%

private def Fits (m : source.GpuMap "triplePlus" text) (im : Elf.Image) : Prop :=
  im.code = text ∧ target.Compatible im ∧ im.arity = m.job.helper.params.length ∧
  im.threads = m.job.shape.threads ∧ (∀ c ∈ m.job.caps, im.metric c.1 ≤ c.2) ∧
  m.job.allocation im.kernel none

private instance (m im) : Decidable (Fits m im) := by unfold Fits; infer_instance

theorem linked :
    checked.bind (fun m => (Elf.decode image).toOption.map (fun im => decide (Fits m im))) =
      some true := by
  rw [← Elf.KernelReplay.equivalent]
  decide +kernel

private theorem ofSome {α : Type} {x : α} {r : Except String α}
    (h : r.toOption = some x) : r = .ok x := by
  cases r with
  | ok y =>
    have eq : y = x := Option.some.inj h
    rw [eq]
  | error => contradiction

theorem deploy (m : source.GpuMap "triplePlus" text) (h : checked = some m) :
    ∃ r : Inspection m.job none image, r.image.code = text ∧ target.Compatible r.image := by
  have ok := linked
  rw [h, Option.bind_some] at ok
  obtain ⟨im,read,fit⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨payload,abi,arity,threads,caps,alloc⟩ := of_decide_eq_true fit
  exact ⟨⟨im,ofSome read,arity,threads,caps,alloc⟩,payload,abi⟩

theorem concrete :
    ∃ m : source.GpuMap "triplePlus" text, checked = some m ∧
      m.job.shape = ⟨1001,128⟩ ∧ m.code = target ∧
      ∀ (x : Inputs m.job.shape m.job.helper)
        (lanes : List (Lane m.job.shape)), lanes.Perm (grid m.job.launchable.1) →
      ∃ events, Native.Accounted m.job none image x lanes events ∧
        (events.map Action.readBytes).sum = 4004 ∧
        (events.map Action.writeBytes).sum = 4004 ∧
        (events.map (Action.vSteps m.job.helper)).sum ≤ 6006 ∧
        events.count .idle = 23 ∧
        ∀ i args w, .store i args w ∈ events → w = Scalar.values args 0 * 3 + 7 := by
  obtain ⟨m,loaded,shape,code,run⟩ := launch
  obtain ⟨r,linked,abi⟩ := deploy m loaded
  exact ⟨m,loaded,shape,code,run r linked abi⟩

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``concrete do
    unless allowed.contains ax do
      throwError "unexpected axiom {ax} in the native deployment proof"

#print axioms concrete
end GpuProof
