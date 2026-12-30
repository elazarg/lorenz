import Lorenz.Plugin.Code

/-!
# Expand a small literal repeat into a sequence

One loop remains around the sequence. This gives every copied break the
same exit and clears the stop flag exactly once. An enclosing loop cannot
copy the expanded body again. The chooser can compare the smaller loop
against a larger module with fewer executed back edges.
-/
namespace Lorenz.Plugin
namespace Unroll

/-- Count both arms of every conditional. Stop inspecting an expression
as soon as it exceeds the available syntax budget. -/
private def expr : Wasm.Expr → Nat → Option Nat
  | _, 0 => none
  | .get _, k+1 | .const _, k+1 => some k
  | .eqz x, k+1 => expr x k
  | .bin _ x y, k+1 => do expr y (← expr x k)
  | .select x y z, k+1 | .branch x y z, k+1 => do expr z (← expr y (← expr x k))

private def body : Code → Nat → Option Nat
  | _, 0 | .loop .., _ => none
  | .skip, k+1 | .stop, k+1 => some k
  | .set _ e, k+1 | .emit e, k+1 | .finish e, k+1 => expr e k
  | .update index _ none _, k+1 => expr index k
  | .update index _ (some value) _, k+1 => do expr value (← expr index k)
  | .seq a b, k+1 => do body b (← body a k)
  | .branch e a b, k+1 | .probe _ _ e a b, k+1 => do body b (← body a (← expr e k))

/-- The checked dynamic repeat starts with this decrement. A trailing
skip can disappear in scalar simplification, leaving just the test. -/
private def countdown (b : Code) : Bool :=
  let first := match b with | .seq a _ => a | _ => b
  match first with
  | .branch (.get i) (.set j (.bin .sub (.get k) (.const w))) .stop =>
    i == j && i == k && w == 1
  | _ => false

/-- One copy plus `n` further copies. A sequence guards its suffix on
the stop flag, and propagates any trap from an executed statement. -/
private def copies (b : Code) : Nat → Code
  | 0 => b
  | n+1 => .seq b (copies b n)

private theorem copies_ok (b : Code) (rs : Stream.Readers) (cap n : Nat) (s : State) :
    visits (.times 1) ((copies b n).eval rs) 1 ([],[]) s =
      visits (.times cap) (b.eval rs) (n+1) ([],[]) s := by
  induction n generalizing s with
  | zero => simp only [copies, visits, Traversal.advance]
  | succ n ih =>
    rw [visits, visits]
    simp only [copies, Code.eval, Traversal.advance, bind, Option.bind_some]
    cases h : b.eval rs s with
    | none => rfl
    | some t =>
      cases stop : t.stopped with
      | true => simp [stop]
      | false =>
        simp only [Option.bind_some, stop, Bool.false_eq_true, ite_false]
        exact ih t

/-- Try two through eight visits with up to 512 nodes for the copied
statements, expressions and joining sequences together. -/
private def expand (t : Traversal) (b : Code) : Code :=
  if countdown b then .loop t b else
  match t with
  | .times 0 => .skip
  | .times (n+1) =>
    if 1 ≤ n && n < 8 && (body b ((512 - n) / (n+1))).isSome then
      .loop (.times 1) (copies b n)
    else .loop t b
  | _ => .loop t b

private theorem expand_ok (t : Traversal) (b : Code) (rs : Stream.Readers) (s : State) :
    (expand t b).eval rs s = (Code.loop t b).eval rs s := by
  unfold expand
  split
  · rfl
  split
  · rfl
  · split
    · exact copies_ok b rs _ _ s
    · rfl
  · rfl

end Unroll

def Code.unroll : Code → Code
  | .seq a b => .seq a.unroll b.unroll
  | .branch e y n => .branch e y.unroll n.unroll
  | .probe r i e y n => .probe r i e y.unroll n.unroll
  | .loop t b => Unroll.expand t b.unroll
  | p => p

theorem Code.unroll_correct (p : Code) (rs : Stream.Readers) (s : State) :
    p.unroll.eval rs s = p.eval rs s := by
  induction p generalizing s with
  | loop t b ih => rw [unroll, Unroll.expand_ok, eval, eval, funext ih]
  | _ => simp_all only [unroll, eval]

end Lorenz.Plugin
