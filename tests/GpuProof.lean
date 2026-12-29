import Lorenz.Gpu.Source

/-!
Check the Lorenz source and the 104 machine-code bytes of the gfx90a
`run` symbol. The conclusion applies to any inspected ELF wrapper whose
code, argument layout and resource declarations match this body.
-/
namespace GpuProof
open Lorenz Lorenz.Gpu Lorenz.Gpu.Launch

def program := "
  fn triplePlus(word x) returns word steps infer {
    return x * 3 + 7;
  }
  comptime count = 1001;
  comptime size = @count * 4;
  gpu triplePlus {
    items @count;
    threads 128;
    read_bytes <= @size;
    write_bytes <= @size;
    lorenz_steps <= 6006;
    vgprs <= 4;
    sgprs <= 11;
    vgpr_spills <= 0;
    sgpr_spills <= 0;
    group_bytes <= 0;
    private_bytes <= 0;
    code_bytes <= 104;
  }"

def source : Named.Source := .single program

def text := ByteArray.mk #[
  0x00,0x00,0x00,0xd2,0x06,0x0e,0x01,0x04,0xe9,0x03,0x00,0xb0,0x00,0x00,0x98,0x7d,
  0x6a,0x20,0x80,0xbe,0x13,0x00,0x88,0xbf,0x02,0x00,0x0a,0xc0,0x00,0x00,0x00,0x00,
  0x80,0x02,0x02,0x7e,0x00,0x00,0x8f,0xd2,0x82,0x00,0x02,0x00,0x7f,0xc0,0x8c,0xbf,
  0x01,0x02,0x06,0x7e,0x00,0x00,0x04,0x32,0x03,0x03,0x06,0x38,0x00,0x80,0x50,0xdc,
  0x02,0x00,0x7f,0x02,0x03,0x02,0x06,0x7e,0x02,0x00,0x00,0x32,0x03,0x03,0x02,0x38,
  0x70,0x0f,0x8c,0xbf,0x02,0x00,0xe8,0xd1,0x02,0x07,0x1d,0x02,0x00,0x80,0x70,0xdc,
  0x00,0x02,0x7f,0x00,0x00,0x00,0x81,0xbf]

def target : Native.Code :=
  ⟨.shiftOr 7, some 1001, 1, .mad (.arg 0) (.lit 3) (.lit 7), 4, 11⟩

def checked := source.gpuMap? "triplePlus" text

theorem accepted :
    (checked.map fun m => (m.job.shape,m.code,m.job.helper.cost)) =
      some (⟨1001,128⟩,target,6) := by decide +kernel

private theorem inactive {s h} {x : Inputs s h} {events : List (Action s)}
    (p : events.Perm (trace x)) : events.count .idle = s.lanes - s.items := by
  rw [p.count_eq,trace,List.count_append,List.count_replicate_self]
  have no : Action.idle ∉ List.ofFn (reference x) := by simp [List.mem_ofFn,reference]
  rw [List.count_eq_zero_of_not_mem no,Nat.zero_add]

private theorem arithmetic (args : List Scalar.Word) :
    target.value.eval (Scalar.values args) = Scalar.values args 0 * 3 + 7 := by
  have same := target.value.equiv (Scalar.values args)
  exact (Option.some.inj same).symm

/-- Any inspection matching the checked text and ABI justifies all
1,001 computations, including their wrapping arithmetic, the partial
workgroup, exact logical I/O and the original source work bound. -/
theorem launch :
    ∃ m : source.GpuMap "triplePlus" text, checked = some m ∧
      m.job.shape = ⟨1001,128⟩ ∧ m.code = target ∧
      ∀ {p bytes} (r : Inspection m.job p bytes), r.image.code = text →
        target.Compatible r.image → ∀ (x : Inputs m.job.shape m.job.helper)
          (lanes : List (Lane m.job.shape)), lanes.Perm (grid m.job.launchable.1) →
        ∃ events, Native.Accounted m.job p bytes x lanes events ∧
          (events.map Action.readBytes).sum = 4004 ∧
          (events.map Action.writeBytes).sum = 4004 ∧
          (events.map (Action.vSteps m.job.helper)).sum ≤ 6006 ∧
          events.count .idle = 23 ∧
          ∀ i args w, .store i args w ∈ events → w = Scalar.values args 0 * 3 + 7 := by
  obtain ⟨m,loaded,signature⟩ := Option.map_eq_some_iff.mp accepted
  simp only [Prod.mk.injEq] at signature
  obtain ⟨shape,code,cost⟩ := signature
  refine ⟨m,loaded,shape,code,?_⟩
  intro p bytes r linked abi x lanes order
  obtain ⟨events,ok⟩ := m.end_to_end r linked (code ▸ abi) x order
  refine ⟨events,ok,?_,?_,?_,?_,?_⟩
  · rw [ok.reads,shape,← m.arity,code]
    rfl
  · rw [ok.writes,shape]
    rfl
  · apply Nat.le_trans ok.work
    rw [shape,cost]
    decide
  · rw [inactive ok.effects,shape]
    rfl
  · intro i args w member
    have paid := (ok.paid member).2.1
    rw [m.job.helper.within_spec,Scalar.limit,ite_eq_left (m.job.helper.paid _)] at paid
    have same : m.job.helper.eval args = w := (Prod.mk.inj (Option.some.inj paid)).1
    rw [← same,← m.body.computed,code,arithmetic]

end GpuProof

open GpuProof in
def main : IO Unit := do
  unless checked.isSome do throw (IO.userError "native source replay failed")
  let changed := Lorenz.Named.Source.single (program.replace "3 + 7" "3 + 8")
  if (changed.gpuMap? "triplePlus" text).isSome then throw (IO.userError "wrong source formula")
  if (source.gpuMap? "triplePlus" (text.set! 8 0xea)).isSome then
    throw (IO.userError "wrong number of active lanes")
  -- The changed addend still decodes as a legal multiply-add.
  let altered := text.set! 90 0x21
  unless (Lorenz.Gpu.Native.Read.decode altered).toOption.isSome do
    throw (IO.userError "malformed arithmetic control")
  if (source.gpuMap? "triplePlus" altered).isSome then throw (IO.userError "wrong addend")
  IO.println "Checked source, native instructions, tail lanes and resource caps"
