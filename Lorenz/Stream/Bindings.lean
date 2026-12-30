import Lorenz.Stream.Append
import Lorenz.Stream.Until

/-! Rewrite the leading assignments of a stream while preserving the remaining
control flow, including the guards that suppress execution after a break. -/
namespace Lorenz.Stream.Prefix
open Scalar Fold

abbrev Bindings := List (String × Expr)

def run : Bindings → Frame → Frame
  | [], f => f
  | (k,e)::bs, f => run bs (f.write k (e.eval f.env))

/-- Accumulate in reverse order. Only a fully consumed left operand
allows traversal into the right operand of a sequence. -/
private def collect : Block → Bindings → Bindings × Option Block
  | .skip, acc => (acc,none)
  | .step (.assign k e), acc => ((k,e)::acc,none)
  | .seq a b, acc =>
    let (bs,rest) := collect a acc
    match rest with
    | none => collect b bs
    | some t => (bs,some (.seq t b))
  | b, acc => (acc,some b)

private def prepend : Bindings → Block → Block
  | [], b => b
  | (k,e)::bs, b => .seq (.step (.assign k e)) (prepend bs b)

def optimize (g : Bindings → Bindings) (b : Block) : Block :=
  let (bs,rest) := collect b []
  prepend (g bs.reverse) (rest.getD .skip)

private theorem run_append (as bs : Bindings) (f : Frame) :
    run (as ++ bs) f = run bs (run as f) := by
  induction as generalizing f <;> simp_all [run]

private theorem collect_ok (b : Block) (acc : Bindings) :
    let (bs,rest) := collect b acc
    let t := rest.getD .skip
    t.exits = b.exits ∧ t.appends = b.appends ∧
      ∀ rs f, exec rs t (run bs.reverse f) = exec rs b (run acc.reverse f) := by
  induction b generalizing acc with
  | skip | call | branch | scan => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | step a =>
    cases a <;> try exact ⟨rfl,rfl,fun _ _ => rfl⟩
    exact ⟨rfl,rfl,by intro rs f; simp [run_append,run,exec_skip,exec_step,Act.apply]⟩
  | seq a b left right =>
    have l := left acc
    generalize h : collect a acc = pair at l
    obtain ⟨bs,rest⟩ := pair
    cases rest with
    | none =>
      obtain ⟨x,y,e⟩ := l
      obtain ⟨z,w,r⟩ := right bs
      simp only [Option.getD_none,Block.exits,Block.appends,exec_skip] at x y e
      simp only [collect,h,Block.exits,Block.appends,← x,← y,Bool.false_or,Bool.true_and]
      refine ⟨z,w,?_⟩
      intro rs f
      simp only [exec_seq,← x,Bool.false_and,Bool.false_eq_true,ite_false,← e,r]
    | some t =>
      obtain ⟨x,y,e⟩ := l
      simp only [Option.getD_some] at x y e
      simp [collect,h,Block.exits,Block.appends,x,y,exec_seq,e]

private theorem prepend_ok (bs : Bindings) (b : Block) :
    (prepend bs b).exits = b.exits ∧ (prepend bs b).appends = b.appends ∧
      ∀ rs f, exec rs (prepend bs b) f = exec rs b (run bs f) := by
  induction bs with
  | nil => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons p bs ih =>
    obtain ⟨x,y,e⟩ := ih
    simp [prepend,Block.exits,Block.appends,x,y,exec_seq,exec_step,Act.apply,e,run]

theorem optimize_exec (g : Bindings → Bindings) (sound : ∀ bs f, run (g bs) f = run bs f)
    (b : Block) (rs : Readers) (f : Frame) : exec rs (optimize g b) f = exec rs b f := by
  simp only [optimize,(prepend_ok _ _).2.2,sound]
  exact (collect_ok b []).2.2 rs f

theorem optimize_exits (g : Bindings → Bindings) (b : Block) :
    (optimize g b).exits = b.exits := by
  simp only [optimize,(prepend_ok _ _).1]
  exact (collect_ok b []).1

theorem optimize_appends (g : Bindings → Bindings) (b : Block) :
    (optimize g b).appends = b.appends := by
  simp only [optimize,(prepend_ok _ _).2.1]
  exact (collect_ok b []).2.1

end Lorenz.Stream.Prefix
