import Lorenz.Plugin.Code

/-!
# Local reductions on the open plugin pass

The target can trap on division and remainder by zero. Scalar rewrites
preserve failure as well as successful values, even on code that did not
come from the source language. A conditional evaluates one arm, whereas
a select evaluates both. No transformation duplicates a subtree.
-/
namespace Lorenz.Plugin
open Wasm (Bin Env Expr Word truth)

namespace Optimize

private def right (op : Bin) (x : Expr) (b : Word) : Expr :=
  let raw := Expr.bin op x (.const b)
  if b = 0 then
    match op with
    | .add | .sub | .bor | .xor | .shl | .shr => x
    | .eq | .le => .eqz x
    | .gt => .bin .ne x (.const 0)
    | _ => raw
  else if b = 1 ∧ (op = .mul ∨ op = .div) then x
  else raw

private def left (op : Bin) (a : Word) (y : Expr) : Expr :=
  let raw := Expr.bin op (.const a) y
  if a = 0 then
    match op with
    | .add | .bor | .xor => y
    | .eq | .ge => .eqz y
    | .lt | .ne => .bin .ne y (.const 0)
    | _ => raw
  else if a = 1 ∧ op = .mul then y
  else raw

private theorem positive (v : Word) : 0#32 < v ↔ v ≠ 0#32 := by
  simp [BitVec.lt_def, BitVec.toNat_eq, Nat.pos_iff_ne_zero]

private theorem right_ok (w : Env) (op : Bin) (x : Expr) (b : Word) :
    (right op x b).eval w = (.bin op x (.const b) : Expr).eval w := by
  unfold right
  dsimp only
  split
  · subst b
    cases h : x.eval w <;> cases op <;> simp [Expr.eval, h, Bin.apply, truth, positive]
  split
  · rename_i h
    obtain ⟨rfl, rfl | rfl⟩ := h <;> cases h : x.eval w <;> simp [Expr.eval, h, Bin.apply]
  · rfl

private theorem left_ok (w : Env) (op : Bin) (a : Word) (y : Expr) :
    (left op a y).eval w = (.bin op (.const a) y : Expr).eval w := by
  unfold left
  dsimp only
  split
  · subst a
    cases h : y.eval w <;> cases op <;> simp [Expr.eval, h, Bin.apply, truth, positive]
    all_goals simp only [@eq_comm Word (0#32)]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    cases h : y.eval w <;> simp [Expr.eval, h, Bin.apply]
  · rfl

private def binary (op : Bin) : Expr → Expr → Expr
  | .const a, .const b =>
    match op.apply a b with
    | some v => .const v
    | none => .bin op (.const a) (.const b)
  | x, .const b => right op x b
  | .const a, y => left op a y
  | x, y => .bin op x y

private theorem binary_ok (w : Env) (op : Bin) (x y : Expr) :
    (binary op x y).eval w = (Expr.bin op x y).eval w := by
  unfold binary
  split
  · split
    · next h => exact h.symm
    · rfl
  · apply right_ok
  · apply left_ok
  · rfl

private def eqz : Expr → Expr
  | .const k => .const (truth (k == 0))
  | x => .eqz x

private theorem eqz_ok (w : Env) (x : Expr) : (eqz x).eval w = (Expr.eqz x).eval w := by
  cases x <;> rfl

/-- Both scalar and statement conditionals inspect zero versus nonzero.
Reversing the arms removes a negation without evaluating the skipped arm. -/
private def choose {α : Type} (mk : Expr → α → α → α) : Expr → α → α → α
  | .const k, y, n => if k = 0 then n else y
  | .eqz x, y, n => choose mk x n y
  | .bin .ne x (.const k), y, n =>
    if k = 0 then choose mk x y n else mk (.bin .ne x (.const k)) y n
  | t, y, n => mk t y n

private theorem choose_ok {α β : Type} (w : Env) (eval : α → Option β)
    (mk : Expr → α → α → α)
    (rule : ∀ t y n, eval (mk t y n) =
      (t.eval w).bind fun v => if v = 0 then eval n else eval y)
    (t : Expr) (y n : α) :
    eval (choose mk t y n) = (t.eval w).bind fun v => if v = 0 then eval n else eval y := by
  induction t generalizing y n with
  | const k =>
    rw [choose]
    split <;> simp_all only [Expr.eval, Option.bind_some, ite_true, ite_false]
  | eqz x ih =>
    rw [choose, ih]
    cases h : x.eval w <;> simp [Expr.eval, h, truth]
  | bin op x z ih _ =>
    cases op <;> try apply rule
    cases z <;> try apply rule
    rw [choose]
    split
    · rename_i h
      subst h
      rw [ih]
      cases h : x.eval w <;> simp [Expr.eval, h, Bin.apply, truth]
    · apply rule
  | _ => apply rule

/-- A constant condition alone cannot justify dropping an operand of
an eager select. When both arms are constants neither can trap. -/
private def select : Expr → Expr → Expr → Expr
  | .const a, .const b, .const c => .const (if c = 0 then b else a)
  | x, y, c => .select x y c

private theorem select_ok (w : Env) (x y c : Expr) :
    (select x y c).eval w = (Expr.select x y c).eval w := by
  unfold select
  split <;> rfl

private def scalar : Expr → Expr
  | .const k => .const k
  | .get i => .get i
  | .eqz x => eqz (scalar x)
  | .bin op x y => binary op (scalar x) (scalar y)
  | .select x y c => select (scalar x) (scalar y) (scalar c)
  | .branch t y n => choose .branch (scalar t) (scalar y) (scalar n)

private theorem scalar_ok (w : Env) (x : Expr) : (scalar x).eval w = x.eval w := by
  induction x with
  | branch t y n it iy ineg =>
    rw [scalar, choose_ok w (Expr.eval w) Expr.branch (fun _ _ _ => rfl), it, iy, ineg]
    rfl
  | _ => simp_all only [scalar, eqz_ok, binary_ok, select_ok, Expr.eval]

/-- An empty conditional can still trap. A conservative syntactic test
is enough to erase it when its condition uses only total operations. -/
private def total : Expr → Bool
  | .const _ | .get _ => true
  | .eqz x => total x
  | .bin op x y => op != .div && op != .rem && total x && total y
  | .branch x y z | .select x y z => total x && total y && total z

private theorem total_ok (w : Env) (e : Expr) (ok : total e = true) :
    ∃ v, e.eval w = some v := by
  induction e with
  | const | get => exact ⟨_, rfl⟩
  | eqz x ih =>
    obtain ⟨_, hx⟩ := ih ok
    rw [Expr.eval, hx]
    exact ⟨_, rfl⟩
  | bin op x y ix iy =>
    simp [total] at ok
    obtain ⟨_, hx⟩ := ix ok.1.2
    obtain ⟨_, hy⟩ := iy ok.2
    cases op <;> simp_all [Expr.eval, Bin.apply]
  | branch x y z ix iy iz | select x y z ix iy iz =>
    simp [total] at ok
    obtain ⟨_, hx⟩ := ix ok.1.1
    obtain ⟨_, hy⟩ := iy ok.1.2
    obtain ⟨_, hz⟩ := iz ok.2
    simp [Expr.eval, hx, hy, hz] <;> split <;> exact ⟨_, rfl⟩

private def branch (t : Expr) : Code → Code → Code
  | .skip, .skip => if total t then .skip else .branch t .skip .skip
  | y, n => .branch t y n

private theorem branch_ok (rs : Stream.Readers) (s : State) (t : Expr) (y n : Code) :
    (branch t y n).eval rs s = (t.eval s.env).bind fun v =>
      if v = 0 then n.eval rs s else y.eval rs s := by
  unfold branch
  split
  · split
    · rename_i h
      obtain ⟨_, ht⟩ := total_ok s.env _ h
      simp [Code.eval, ht]
    · rfl
  · rfl

/-- A trailing skip has no effect. A leading skip may observe a pending
stop in the incoming state and prevent the second statement from running. -/
private def seq : Code → Code → Code
  | a, .skip => a
  | .stop, _ => .stop
  | a, b => .seq a b

private theorem seq_ok (rs : Stream.Readers) (s : State) (a b : Code) :
    (seq a b).eval rs s = (Code.seq a b).eval rs s := by
  unfold seq
  split
  · simp only [Code.eval]
    cases a.eval rs s <;> simp
  · rfl
  · rfl

end Optimize

open Optimize

/-- Fold scalar constants and identities, then simplify the enclosing
conditionals. Scans and probes retain their local writes, even when
their bodies or arms simplify to skips. -/
def Code.optimize : Code → Code
  | .skip => .skip
  | .stop => .stop
  | .set i x => .set i (scalar x)
  | .emit x => .emit (scalar x)
  | .finish x => .finish (scalar x)
  | .seq a b => Optimize.seq a.optimize b.optimize
  | .branch t y n => choose Optimize.branch (scalar t) y.optimize n.optimize
  | .probe r i x y n => .probe r i (scalar x) y.optimize n.optimize
  | .scan r i b => .scan r i b.optimize

/-- Equality includes traps, locals, pending writes, high water and stop state. -/
theorem Code.optimize_correct (p : Code) (rs : Stream.Readers) (s : State) :
    p.optimize.eval rs s = p.eval rs s := by
  induction p generalizing s with
  | branch t y n iy ineg =>
    rw [optimize, choose_ok s.env (fun a => Code.eval rs a s) Optimize.branch (branch_ok rs s),
      scalar_ok, iy, ineg]
    rfl
  | scan r i b ih => rw [optimize, eval, eval, funext ih]
  | _ => simp_all only [optimize, seq_ok, eval, scalar_ok]

end Lorenz.Plugin
