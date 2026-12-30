import Lorenz.Owner.Footer
import Lorenz.Owner.Copy

/-!
# Return the original buffer after a speculative scan

A rollback discards the uncommitted output before copying the input. The
copy binds one word, so the receipt must be independent of the old value
of that binder. All other registers, including the measured work, survive.
-/
namespace Lorenz.Owner
open Scalar Stream.Fold Loan.Measured

namespace Script
variable (key : String)

mutual
private def independent : Expr → Bool
  | .lit _ => true
  | .var k => k != key
  | .unary _ x => independent x
  | .bin _ x y => independent x && independent y
  | .select t x y => independent t && independent x && independent y
  | .call _ xs => independentArgs xs

private def independentArgs : Args → Bool
  | .nil => true
  | .cons x xs => independent x && independentArgs xs
end

private def AgreeOn (v w : Env) := ∀ k, k ≠ key → v k = w k

variable {key} {v w : Env}
mutual
private theorem independent_run (same : AgreeOn key v w) (x : Expr) (ok : independent key x) :
    x.run v = x.run w := by
  cases x with
  | lit => rfl
  | var k => rw [Expr.run,Expr.run,same k (by simpa [independent] using ok)]
  | unary _ x => rw [Expr.run,Expr.run,independent_run same x ok]
  | bin _ x y =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [Expr.run,Expr.run,independent_run same x a,independent_run same y b]
  | select t x y =>
    simp only [independent,Bool.and_eq_true] at ok
    rw [Expr.run,Expr.run,independent_run same t ok.1.1,independent_run same x ok.1.2,
      independent_run same y ok.2]
  | call _ xs => rw [Expr.run,Expr.run,independent_args same xs ok]

private theorem independent_args (same : AgreeOn key v w) (xs : Args) (ok : independentArgs key xs) :
    xs.run v = xs.run w := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [Args.run,Args.run,independent_run same x a,independent_args same xs b]
end

private theorem independent_eval (same : AgreeOn key v w) (x : Expr) (ok : independent key x) :
    x.eval v = x.eval w := congrArg Prod.fst (independent_run same x ok)

/-- An assignment to the binder hides the old value for the remainder of that path. -/
private def ignores (key : String) : Script → Bool
  | .bind k e p => independent key e && (k == key || ignores key p)
  | .branch e a b => independent key e && ignores key a && ignores key b
  | .reply h runs => h.all (independent key) &&
      runs.all (fun (n,x) => independent key n && independent key x)
  | .deny => true

private theorem ignores_eval (p : Script) (same : AgreeOn key v w) (ok : p.ignores key) :
    p.eval v = p.eval w := by
  induction p generalizing v w with
  | deny => rfl
  | bind k e p ih =>
    simp only [ignores,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    rw [eval,eval,independent_eval same e ok.1]
    rcases ok.2 with rfl | rest
    · apply congrArg p.eval
      funext x
      unfold put
      split
      · rfl
      · exact same x ‹_›
    · apply ih _ rest
      intro x ne
      simp only [put,same x ne]
  | branch e a b ha hb =>
    simp only [ignores,Bool.and_eq_true] at ok
    rw [eval,eval,independent_eval same e ok.1.1,ha same ok.1.2,hb same ok.2]
  | reply h runs =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp only [eval,List.flatMap_def]
    refine congrArg some (congr (congrArg List.append ?_) (congrArg List.flatten ?_))
    · exact List.map_congr_left fun e mem => independent_eval same e (List.all_eq_true.mp head e mem)
    · apply List.map_congr_left
      rintro ⟨n,x⟩ mem
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tail (n,x) mem)
      simp only [independent_eval same n a,independent_eval same x b]

end Script

def rollback (p : Script) : Option Stream.Block :=
  if p.ignores (slot "") then
    some (.seq (.step (.finish (.lit 0))) (.seq copyInput p.improve.body))
  else none

theorem rollback_ok (xs : List Word) (s : Stream.Frame) (live : s.stopped = false)
    (mark : s.sink.mark = 0) (p : Script) {b : Stream.Block} (ok : rollback p = some b) :
    packet (exec [xs] b s) = (p.eval s.env).map (xs ++ ·) := by
  unfold rollback at ok
  split at ok
  · rename_i clean
    cases ok
    let t := { s with sink := s.sink.finish 0 }
    have empty : t.output.reverse = [] := by
      simp [t,Stream.Frame.output,Stream.Sink.finish_data,Stream.Sink.committed,mark]
    obtain ⟨out,_,active⟩ := copy_exec xs t live
    rw [empty,List.nil_append] at out
    have same := p.ignores_eval (copy_env xs t) clean
    have discard : exec [xs] (.step (.finish (.lit 0))) s = t := rfl
    have closed : copyInput.exits = false := rfl
    simp only [exec_seq,Stream.Block.exits,closed,Bool.false_and,Bool.false_eq_true,ite_false,discard]
    rw [Script.append_packet _ _ _ active,Script.improve_ok,same,out]
    rfl
  · contradiction

end Lorenz.Owner
