import Lorenz.BitTest
import Lorenz.Plugin.Code
import Lorenz.Stream.RowAccess
import Lorenz.Wasm.Analyze

/-!
# Local reductions on the open plugin pass

The target can trap on division and remainder by zero. Scalar rewrites
preserve failure as well as successful values, even on code that did not
come from the source language. A conditional evaluates one arm, whereas
a select evaluates both. No transformation duplicates a subtree.
-/
namespace Lorenz.Plugin
open Wasm (Bin Domain Env Expr Word truth)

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

private def simplify : Expr → Expr
  | .const k => .const k
  | .get i => .get i
  | .eqz x => eqz (simplify x)
  | .bin op x y => binary op (simplify x) (simplify y)
  | .select x y c => select (simplify x) (simplify y) (simplify c)
  | .branch t y n => choose .branch (simplify t) (simplify y) (simplify n)

private theorem simplify_ok (w : Env) (x : Expr) : (simplify x).eval w = x.eval w := by
  induction x with
  | branch t y n it iy ineg =>
    rw [simplify, choose_ok w (Expr.eval w) Expr.branch (fun _ _ _ => rfl), it, iy, ineg]
    rfl
  | _ => simp_all only [simplify, eqz_ok, binary_ok, select_ok, Expr.eval]

/-- Ask the word checker for a range after local simplification. A
singleton proves a value even when an input is still mentioned, e.g.
`(x & 255) > 255`. Failed analysis leaves the expression intact. -/
private def scalar (x : Expr) : Expr :=
  let e := simplify x
  match (e.analyze Domain.full).bind (·.range.single) with
  | some v => .const v
  | none => e

private theorem scalar_ok (w : Env) (x : Expr) : (scalar x).eval w = x.eval w := by
  refine Eq.trans ?_ (simplify_ok w x)
  unfold scalar
  dsimp only
  split
  · rename_i h
    obtain ⟨_,analysis,single⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,eq,within,_⟩ := Expr.analyze_sound analysis (Domain.full_models w)
    rw [eq, Wasm.Range.single_ok within single]
    rfl
  · rfl

/-- Discarding a test or evaluating both arms requires ruling out a
trap on every input. The same interval proof works for both uses. -/
private def total (e : Expr) : Bool := (e.analyze Domain.full).isSome

private theorem total_ok (w : Env) (e : Expr) (ok : total e = true) :
    ∃ v, e.eval w = some v := by
  obtain ⟨_,analysis⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨v,eq,_⟩ := Expr.analyze_sound analysis (Domain.full_models w)
  exact ⟨v,eq⟩

/-- Replace a comparison by the masked word only where its magnitude
cannot be observed. The nonliteral operand is still evaluated once. -/
private def bitTest (t : Expr) : Expr :=
  match t with
  | .bin .eq (.bin .band x (.const m)) (.const k)
  | .bin .eq (.const k) (.bin .band x (.const m))
  | .bin .eq (.bin .band (.const m) x) (.const k)
  | .bin .eq (.const k) (.bin .band (.const m) x) =>
    if m = k ∧ BitTest.single m then .bin .band x (.const m) else t
  | _ => t

private theorem bitTest_ok (rs : Stream.Readers) (s : State) (t : Expr) (y n : Code) :
    (Code.branch (bitTest t) y n).eval rs s = (Code.branch t y n).eval rs s := by
  unfold bitTest
  split <;> try rfl
  all_goals
    split
    · rename_i h
      obtain ⟨rfl,h⟩ := h
      rename_i x _
      cases e : x.eval s.env <;> simp only [Code.eval,Expr.eval,Bin.apply,e,bind,Option.bind]
      rename_i v
      try rw [BitVec.and_comm _ v]
      first | rw [BitTest.set_eq _ h] | rw [Bool.beq_comm,BitTest.set_eq _ h]
      simp [truth]
    · rfl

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

/-- Simplify the merge comparison in its shadowed environment. Keep both
head bindings and the chosen item even for a constant comparison. -/
private def traversal : Traversal → Traversal
  | .merge a b x y e i => .merge a b x y (scalar e) i
  | t => t

private theorem visits_ok (t : Traversal) (body : State → Option State)
    (n : Nat) (rest : Tails) (s : State) :
    visits (traversal t) body n rest s = visits t body n rest s := by
  have step (r : Tails) (u : State) (k : Nat) :
      (traversal t).advance r u k = t.advance r u k := by
    cases t <;> simp only [traversal, Traversal.advance, scalar_ok]
  induction n generalizing rest s with
  | zero => rfl
  | succ _ ih => simp only [visits, step, ih]

end Optimize

open Optimize

/-- Fold scalar constants and identities, then simplify the enclosing
conditionals. Scans and probes retain their local writes, even when
their bodies or arms simplify to skips. The update expression stays
inside the successful lookup, in the environment with the old word. -/
def Code.optimizeWith (bits : Bool) : Code → Code
  | .skip => .skip
  | .stop => .stop
  | .set i x => .set i (scalar x)
  | .emit x => .emit (scalar x)
  | .finish x => .finish (scalar x)
  | .update index old value hit => .update (scalar index) old (value.map scalar) hit
  | .seq a b => Optimize.seq (a.optimizeWith bits) (b.optimizeWith bits)
  | .branch t y n =>
    let t' := scalar t
    choose Optimize.branch (if bits then bitTest t' else t') (y.optimizeWith bits) (n.optimizeWith bits)
  | .probe r i x y n => .probe r i (scalar x) (y.optimizeWith bits) (n.optimizeWith bits)
  | .loop t b => .loop (traversal t) (b.optimizeWith bits)

/-- Equality includes traps, locals, pending writes, high water and stop state. -/
theorem Code.optimizeWith_correct (bits : Bool) (p : Code) (rs : Stream.Readers) (s : State) :
    (p.optimizeWith bits).eval rs s = p.eval rs s := by
  induction p generalizing s with
  | branch t y n iy ineg =>
    rw [optimizeWith, choose_ok s.env (fun a => Code.eval rs a s) Optimize.branch (branch_ok rs s),
      iy, ineg]
    change (Code.branch (if bits then bitTest (scalar t) else scalar t) y n).eval rs s = _
    cases bits <;> simp only [Bool.false_eq_true,ite_false,ite_true,bitTest_ok] <;>
      rw [eval,eval,scalar_ok]
  | loop t b ih =>
    rw [optimizeWith, eval, eval, funext ih, visits_ok]
    cases t <;> rfl
  | update _ _ v _ => cases v <;> simp only [optimizeWith, Option.map, eval, scalar_ok]
  | _ => simp_all only [optimizeWith, seq_ok, eval, scalar_ok]

abbrev Code.optimize := Code.optimizeWith false

theorem Code.optimize_correct (p : Code) (rs : Stream.Readers) (s : State) :
    p.optimize.eval rs s = p.eval rs s := p.optimizeWith_correct false rs s

namespace Optimize

/-- One common effect can follow the selection. Only the values
speculated from the two arms must be total. The test may still trap. -/
private def fuse (t : Expr) (y n : Code) : Code :=
  let keep := Code.branch t y n
  match y, n with
  | .set i a, .set j b =>
    if i = j ∧ total a ∧ total b then .set i (.select a b t) else keep
  | .emit a, .emit b => if total a ∧ total b then .emit (.select a b t) else keep
  | .finish a, .finish b => if total a ∧ total b then .finish (.select a b t) else keep
  | _, _ => keep

private theorem fuse_ok (rs : Stream.Readers) (s : State) (t : Expr) (y n : Code) :
    (fuse t y n).eval rs s = (Code.branch t y n).eval rs s := by
  unfold fuse
  dsimp only
  split <;> try rfl
  all_goals
    split
    · rename_i h
      try obtain ⟨rfl, h⟩ := h
      obtain ⟨_, ha⟩ := total_ok s.env _ h.1
      obtain ⟨_, hb⟩ := total_ok s.env _ h.2
      cases ht : t.eval s.env <;> simp [Code.eval, Expr.eval, ha, hb, ht] <;> split <;> rfl
    · rfl

/-- Source blocks begin with a skip. Moving that stop check ahead of
the test is safe only if suppressing the test cannot hide a trap. -/
private def predicateBranch (t : Expr) : Code → Code → Code
  | .seq .skip y, .seq .skip n =>
    let keep := Code.branch t (.seq .skip y) (.seq .skip n)
    match fuse t y n with
    | .branch .. => keep
    | effect => if total t then .seq .skip effect else keep
  | y, n => fuse t y n

private theorem predicateBranch_ok (rs : Stream.Readers) (s : State) (t : Expr) (y n : Code) :
    (predicateBranch t y n).eval rs s = (Code.branch t y n).eval rs s := by
  unfold predicateBranch
  split
  · dsimp only
    split
    · rfl
    split
    · rename_i h
      obtain ⟨_, ht⟩ := total_ok s.env t h
      cases stop : s.stopped <;> simp [Code.eval, fuse_ok, ht, stop]
    · rfl
  · apply fuse_ok

/-- Fusing nested conditionals can expose adjacent stop checks. -/
private def chain : Code → Code → Code
  | .skip, .seq .skip b => .seq .skip b
  | a, b => .seq a b

private theorem chain_ok (rs : Stream.Readers) (s : State) (a b : Code) :
    (chain a b).eval rs s = (Code.seq a b).eval rs s := by
  unfold chain
  split
  · cases stop : s.stopped <;> simp [Code.eval, stop]
  · rfl

end Optimize

/-- Trade additional operand evaluations for fewer branch labels
and a single copy of the write, emission or checkpoint instruction. -/
def Code.predicate : Code → Code
  | .seq a b => chain a.predicate b.predicate
  | .branch t y n => predicateBranch t y.predicate n.predicate
  | .probe r i x y n => .probe r i x y.predicate n.predicate
  | .loop t b => .loop t b.predicate
  | p => p

theorem Code.predicate_correct (p : Code) (rs : Stream.Readers) (s : State) :
    p.predicate.eval rs s = p.eval rs s := by
  induction p generalizing s with
  | loop t b ih => rw [predicate, eval, eval, funext ih]
  | _ => simp_all only [predicate, predicateBranch_ok, chain_ok, eval]

/-- A guarded load already binds the requested local. No store is needed
when the simplified replacement is exactly that local. -/
def Code.elideStores : Code → Code
  | .update e old v hit => .update e old (if v = some (.get old) then none else v) hit
  | .seq a b => .seq a.elideStores b.elideStores
  | .branch t a b => .branch t a.elideStores b.elideStores
  | .probe r i e a b => .probe r i e a.elideStores b.elideStores
  | .loop t b => .loop t b.elideStores
  | c => c

theorem Code.elideStores_correct (p : Code) (rs : Stream.Readers) (s : State) :
    p.elideStores.eval rs s = p.eval rs s := by
  induction p generalizing s with
  | update e old v hit =>
    rw [elideStores]
    split
    · next h =>
      subst v
      simp only [eval]
      cases e.eval s.env with
      | none => rfl
      | some k =>
        cases found : s.sink.pending? k.toNat with
        | none => simp [found]
        | some w => simp [found, Expr.eval, Wasm.store, Stream.Sink.put_pending found]; rfl
    · rfl
  | loop t b ih => rw [elideStores, eval, eval, funext ih]
  | _ => simp_all only [elideStores, eval]

end Lorenz.Plugin
