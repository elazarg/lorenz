import Lorenz.Gpu.Decode
import Lorenz.Gpu.Check

/-!
# Native validation

The proof carries the exact bytes, decoded instruction groups and the
linked source helper. It checks the executed index and tail mask as well
as arithmetic. The resource comparison covers every physical register
named by this instruction grammar, including an otherwise dead high word.
-/
namespace Lorenz.Gpu.Native
open Launch

/-- Interpreter of the decoded groups. A lane outside the mask is idle.
An unmasked out-of-bounds memory action is a fault. -/
def Code.step (c : Code) {s : Shape} {h : Scalar.Helper} (x : Inputs s h)
    (l : Lane s) : Option (Action s) := do
  guard (c.inputs == h.params.length)
  let k := (c.index.id l).toNat
  if k ≥ c.bound.getD (2^32) then return .idle
  if live : k < s.items then
    let i : Fin s.items := ⟨k,live⟩
    let args := arguments x i
    return .store i args (c.value.eval (Scalar.values args))
  none

def Code.Compatible (c : Code) (im : Elf.Image) : Prop :=
  im.kernargBytes = 8 * (im.arity + 1) ∧
  c.inputs = im.arity ∧ c.index.width = im.threads ∧
  c.vgprs = im.kernel.vgprs ∧ c.sgprs = im.kernel.sgprs ∧
  im.kernel.waveSize = 64 ∧ im.kernel.groupBytes = 0 ∧ im.kernel.privateBytes = 0 ∧
  -- All supported maps use VCC for the address carry chains, even on
  -- an exact grid with no tail comparison.
  im.vgprSpills = 0 ∧ im.sgprSpills = 0 ∧ im.usesVcc = true

instance (c im) : Decidable (Code.Compatible c im) := by unfold Code.Compatible; infer_instance

structure Certificate (j : Job) (p : Option Profile) (bytes : ByteArray) extends Inspection j p bytes where
  code : Code
  decoded : Read.decode image.code = .ok code
  exact : code.Compatible image
  tail : code.bound.getD j.shape.lanes = j.shape.items
  computed : ∀ xs, code.value.eval (Scalar.values xs) = j.helper.eval xs

/-- The tail and arithmetic have the same proof for any wrapper carrying
this exact instruction stream. The ABI and storage declaration are
checked against the particular linked image at attachment time. -/
structure Code.Implements (c : Code) (j : Job) : Prop where
  tail : c.bound.getD j.shape.lanes = j.shape.items
  computed : ∀ xs, c.value.eval (Scalar.values xs) = j.helper.eval xs

def Code.check (c : Code) (j : Job) : Except String { _ok : Unit // c.Implements j } := do
  if tail : c.bound.getD j.shape.lanes = j.shape.items then
    let src ← Wasm.Kernel.source j.helper
    let some (⟨t,meaning⟩,_) := (Wasm.Kernel.reify Scalar.Term.var c.value.expr).run 1048576
      | throw "inconclusive: native formula too large"
    if equal : Wasm.Kernel.same src.val t then
      return ⟨(),tail,by
        intro xs
        let env := Scalar.values xs
        have read : c.value.expr.eval env = some (t.eval env) := meaning env
        have val := Option.some.inj ((c.value.equiv env).symm.trans read)
        exact val.trans ((Wasm.Kernel.same_sound equal env).symm.trans (src.property xs).symm)⟩
    throw s!"inconclusive: native arithmetic does not establish '{j.helper.name}'"
  throw s!"native tail guard does not match {j.shape.items} items"

def Code.Implements.attach {c : Code} {j : Job} {p : Option Profile} {bytes : ByteArray}
    (body : c.Implements j) (r : Inspection j p bytes) (d : Read.decode r.image.code = .ok c)
    (abi : c.Compatible r.image) : Certificate j p bytes :=
  ⟨r,c,d,abi,body.tail,body.computed⟩

def validate (j : Job) (p : Option Profile) (bytes : ByteArray) :
    Except String (Certificate j p bytes) := do
  let r ← inspect j p bytes
  match d : Read.decode r.image.code with
  | .error msg => throw msg
  | .ok c =>
    if abi : c.Compatible r.image then
      return (← c.check j).property.attach r d abi
    throw "native instruction footprint or ABI does not match the device report"

namespace Certificate
variable {j : Job} {p : Option Profile} {bytes : ByteArray} (r : Certificate j p bytes)

theorem width : r.code.index.width = j.shape.threads :=
  r.exact.2.2.1.trans r.threads

theorem bounds (l : Lane j.shape) :
    l.index < r.code.bound.getD (2^32) ↔ l.index < j.shape.items := by
  have tail := r.tail
  cases eq : r.code.bound with
  | none =>
    simp only [eq,Option.getD_none] at tail
    exact iff_of_true (Nat.lt_trans l.in_grid j.launchable.2) (tail ▸ l.in_grid)
  | some n =>
    simp only [eq,Option.getD_some] at tail
    rw [Option.getD_some,tail]

/-- Equality is per lane. In particular no masked-off lane can touch an
array. It is independent of the host's choice of data and scheduling. -/
theorem step (x : Inputs j.shape j.helper) (l : Lane j.shape) :
    r.code.step x l = some (expected x l) := by
  have n : r.code.inputs = j.helper.params.length := r.exact.2.1.trans r.arity
  simp only [Code.step,n,beq_self_eq_true,
    r.code.index.exact r.width,l.rawIndex_exact j.launchable,expected]
  by_cases live : l.index < j.shape.items
  · have yes := (r.bounds l).mpr live
    simp only [Nat.not_le.mpr yes,ite_false,dite_eq_left live,reference,r.computed]
    rfl
  · have no := Nat.le_of_not_gt (mt (r.bounds l).mp live)
    simp only [no,ite_true,dite_eq_right live]
    rfl

theorem address_ok (a : Region j.shape) (l : Lane j.shape) (live : l.index < j.shape.items) :
    let ptr := address r.code.index a l
    ptr.toNat = a.base + l.index * 4 ∧ ptr.toNat % 4 = 0 ∧
      ptr.toNat + 4 ≤ a.base + j.shape.writeBytes := by
  rw [address_eq _ r.width]
  exact a.access l j.launchable live

theorem full_trace (x : Inputs j.shape j.helper) {lanes : List (Lane j.shape)}
    (order : lanes.Perm (grid j.launchable.1)) :
    ∃ events, lanes.mapM (r.code.step x) = some events ∧
      events.Perm (trace x) ∧
      (events.map Action.readBytes).sum = j.shape.readBytes j.helper.params.length ∧
      (events.map Action.writeBytes).sum = j.shape.writeBytes :=
  map_trace x j.launchable.1 _ (r.step x) order

end Certificate
end Lorenz.Gpu.Native
