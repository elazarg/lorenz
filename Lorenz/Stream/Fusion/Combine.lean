import Lorenz.Stream.Fusion.Rule

/-!
# Fuse a rejection test into a visit

The syntactic proposal is a new first statement. The proof requires
that only the rejection can break this scan, and that all processing
steps are independent of the previous scan's private fields.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)

theorem liveAfter {b : Block} (safe : b.exits = false) {f : Frame} (live : f.stopped = false)
    (rs : Readers) : (exec rs b f).stopped = false := by
  cases h : (exec rs b f).stopped with
  | false => rfl
  | true => exact Bool.noConfusion (safe.symm.trans (b.exits_of_stopped rs f 0 live h))

/-- The parser accumulates a sequence from the left. -/
def prepend (check : Block) : Block → Block
  | .skip => check
  | .seq b c => .seq (prepend check b) c
  | b => .seq check b

private theorem added {check : Block} (exits : check.exits = true) (b : Block) :
    (prepend check b).exits = true := by
  induction b <;> simp_all [prepend,Block.exits]

theorem prepend_exec {check b : Block} (exits : check.exits = true)
    (safe : b.exits = false) (rs : Readers) (f : Frame) :
    let t := exec rs check f
    exec rs (prepend check b) f = if t.stopped then t else exec rs b t := by
  induction b with
  | skip => simp [prepend,exec_skip]
  | seq p q ih _ =>
    have left := (Bool.or_eq_false_iff.mp safe).1
    simp only [prepend,exec_seq,added exits,ih left,Bool.true_and,left,Bool.false_and,
      Bool.false_eq_true,ite_false]
    cases yes : (exec rs check f).stopped
    · simp [liveAfter left yes]
    · simp [yes]
  | _ => simp [prepend,exec_seq,exits]

def reject (valid : String) (test : Expr) : Block :=
  let stop := Block.seq (.seq .skip (.step (.assign valid (.lit 0)))) (.step .stop)
  .seq .skip (.branch (.cond test) stop .skip)

private theorem reject_exec (rs : Readers) (valid : String) (test : Expr) (f : Frame) :
    exec rs (reject valid test) f = if test.eval f.env != 0 then
      {(f.write valid 0) with stopped := true} else f := by
  simp only [reject,exec_seq,exec_skip,exec_step,exec_if,Block.exits,Bool.false_or,
    Bool.false_and,Bool.false_eq_true,ite_false,Act.apply]
  rfl

namespace Rule
variable (r : Rule)

def keys (m : Mode) := if m = .check then r.checked else r.fields

def body (e : Expr) : Mode → Block
  | .check => reject r.valid r.test
  | .process => r.work
  | .fused => prepend (reject r.valid e) r.work

structure Evidence (e : Expr) : Prop where
  width : r.checked.length = r.fields.length
  distinct : r.valid ∉ r.offsets ++ r.checked ++ r.fields
  offsets : ∀ k ∈ r.offsets, k ∉ r.checked ++ r.fields ∧ r.work.preserves k
  closed : r.work.exits = false
  keeps : r.work.preserves r.valid
  privateLocals : Isolated r.privateSlots r.work
  mapped : r.Adapts r.test e

def certify : Check {e : Expr // r.Evidence e} := do
  if ok : r.checked.length = r.fields.length ∧ r.valid ∉ r.offsets ++ r.checked ++ r.fields ∧
      (∀ k ∈ r.offsets, k ∉ r.checked ++ r.fields ∧ r.work.preserves k) ∧
      r.work.exits = false ∧ r.work.preserves r.valid then
    let ⟨test,law⟩ ← r.adapt
    let ⟨isolated⟩ ← isolated r.privateSlots r.work
    return ⟨test,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,isolated,law⟩
  else failure

def guardAt (e : Expr) (m : Mode) := if m = .check then r.test else e

variable {r} {e : Expr}

theorem Evidence.action (proof : r.Evidence e) (m : Mode)
    (rs : Readers) (f : Frame) (live : f.stopped = false) :
    exec rs (r.body e m) f =
      if m ≠ .process ∧ ((r.guardAt e m).eval f.env != 0) then
        {(f.write r.valid 0) with stopped := true}
      else if m = .check then f else exec rs r.work f := by
  cases m with
  | check => simp [body,guardAt,reject_exec]
  | process => simp [body]
  | fused =>
    rw [body,prepend_exec (check := reject r.valid e) rfl proof.closed,reject_exec]
    by_cases h : e.eval f.env = 0#32 <;> simp [guardAt,live,h]

theorem Evidence.keep (proof : r.Evidence e) (m : Mode) (rs : Readers)
    (f : Frame) (live : f.stopped = false) {k : String} (slot : k ∈ r.offsets) :
    (exec rs (r.body e m) f).env k = f.env k := by
  have notValid : k ≠ r.valid := fun eq => proof.distinct (by simp [← eq,slot])
  rw [proof.action m rs f live]
  split
  · simp [env_mk,Frame.env_write,notValid]
  split
  · rfl
  · exact Block.env_eq _ _ _ _ (proof.offsets k slot).2

end Rule
end Lorenz.Stream.Fusion
