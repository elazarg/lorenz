import Lorenz.Wasm.Reify

/-!
# Lowering scalar expressions in an open environment

Symbolic evaluation supplies a checked expression for linked helpers.
Only the caller chooses local indices. A successful lowering proves both
the value of the result and the range of its local reads.
-/

namespace Lorenz.Plugin

/-- Check all local reads, including those in branches that may be skipped. -/
def readsBelow (limit : Nat) : Wasm.Expr → Bool
  | .const _ => true
  | .get i => decide (i < limit)
  | .eqz x => readsBelow limit x
  | .bin _ x y => readsBelow limit x && readsBelow limit y
  | .select x y z | .branch x y z =>
    readsBelow limit x && readsBelow limit y && readsBelow limit z

private def unary (op : Scalar.Un) (x : Wasm.Expr) : Wasm.Expr :=
  match op with
  | .neg => .bin .sub (.const 0) x
  | .bnot => .bin .xor x (.const (BitVec.allOnes 32))
  | .not => .eqz x

private def binary (op : Scalar.Bin) (x y : Wasm.Expr) : Wasm.Expr :=
  match op with
  | .min => .select x y (.bin .le x y)
  | .max => .select y x (.bin .le x y)
  | .div => Wasm.Kernel.guardOp .div x y
  | .mod => Wasm.Kernel.guardOp .rem x y
  | .shl => Wasm.Kernel.guardOp .shl x y
  | .shr => Wasm.Kernel.guardOp .shr x y
  | .add => .bin .add x y | .sub => .bin .sub x y | .mul => .bin .mul x y
  | .eq => .bin .eq x y | .ne => .bin .ne x y
  | .lt => .bin .lt x y | .le => .bin .le x y
  | .gt => .bin .gt x y | .ge => .bin .ge x y
  | .band => .bin .band x y | .bor => .bin .bor x y | .bxor => .bin .xor x y

private theorem unary_eval (op : Scalar.Un) {w : Wasm.Env} {x : Wasm.Expr} {a : Scalar.Word}
    (hx : x.eval w = some a) : (unary op x).eval w = some (op.eval a) := by
  cases op <;> simp [unary, Wasm.Expr.eval, hx, Wasm.Bin.apply, Scalar.Un.eval, Wasm.truth,
    Scalar.flag, BitVec.zero_sub]
  exact BitVec.xor_allOnes

private theorem binary_eval (op : Scalar.Bin) {w : Wasm.Env} {x y : Wasm.Expr}
    {a b : Scalar.Word} (hx : x.eval w = some a) (hy : y.eval w = some b) :
    (binary op x y).eval w = some (op.eval a b) := by
  cases op <;> simp only [binary, Wasm.Kernel.guardOp, Wasm.Expr.eval, hx, hy,
    bind, Option.bind_some, pure, Wasm.Bin.apply, Scalar.Bin.eval] <;> try rfl
  case min | max => by_cases le : a ≤ b <;> simp [Wasm.truth, le]
  case div | mod =>
    by_cases z : b = 0
    · subst b; simp
    · rw [ite_eq_right z, ite_eq_right z]
  case shl | shr =>
    by_cases small : b.toNat < 32
    · simp [Wasm.truth, BitVec.lt_def, small, Nat.mod_eq_of_lt small]
    · simp [Wasm.truth, BitVec.lt_def, small]

private def Correct (slot : String → Option Nat) (value : Scalar.Env → Scalar.Word)
    (t : Wasm.Expr) : Prop :=
  (∀ (s : Scalar.Env) (w : Wasm.Env), (∀ name i, slot name = some i → w i = s name) →
    t.eval w = some (value s)) ∧
  (∀ n, (∀ name i, slot name = some i → i < n) → readsBelow n t = true)

private def lowerTerm (slot : String → Option Nat) : Nat → (e : Scalar.Term String) →
    Except String {t : Wasm.Expr // Correct slot (fun s => e.eval s) t}
  | 0, _ => throw "inconclusive: scalar expression depth exceeds target limit"
  | _+1, .lit x => return ⟨.const x, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | _+1, .var name => do
    match eq : slot name with
    | none => throw s!"unbound scalar name '{name}'"
    | some i =>
      unless i < Wasm.maxLocals do throw s!"local index for '{name}' exceeds target limit"
      return ⟨.get i, fun _ _ known => congrArg some (known _ _ eq),
        fun _ bound => decide_eq_true (bound _ _ eq)⟩
  | d+1, .unary op x => do
    let ⟨u,hu,ru⟩ ← lowerTerm slot d x
    return ⟨unary op u, fun s w h => unary_eval op (hu s w h), by
      intro n bound
      cases op <;> simp [unary, readsBelow, ru n bound]⟩
  | d+1, .bin op x y => do
    let ⟨u,hu,ru⟩ ← lowerTerm slot d x
    let ⟨v,hv,rv⟩ ← lowerTerm slot d y
    return ⟨binary op u v, fun s w h => binary_eval op (hu s w h) (hv s w h), by
      intro n bound
      cases op <;> simp [binary, Wasm.Kernel.guardOp, readsBelow, ru n bound, rv n bound]⟩
  | d+1, .select c x y => do
    let ⟨test,ht,rt⟩ ← lowerTerm slot d c
    let ⟨u,hu,ru⟩ ← lowerTerm slot d x
    let ⟨v,hv,rv⟩ ← lowerTerm slot d y
    return ⟨.select u v test, by
      intro s w h
      simp only [Wasm.Expr.eval, hu s w h, hv s w h, ht s w h, bind, Option.bind_some, pure,
        Scalar.Term.eval, bne_iff_ne]
      split <;> simp_all, by
      intro n bound
      simp [readsBelow, ru n bound, rv n bound, rt n bound]⟩

-- Guards and comparisons can reuse an operand. Count its expanded
-- occurrences before a downstream encoder or cost calculation visits it.
private def remaining : Nat → Wasm.Expr → Nat → Option Nat
  | 0, _, _ | _, _, 0 => none
  | _+1, .const _, n+1 | _+1, .get _, n+1 => some n
  | d+1, .eqz x, n+1 => remaining d x n
  | d+1, .bin _ x y, n+1 => do remaining d y (← remaining d x n)
  | d+1, .branch x y z, n+1 | d+1, .select x y z, n+1 => do
    remaining d z (← remaining d y (← remaining d x n))

private def checked (slot : String → Option Nat) (e : Scalar.Expr) :
    Except String {t : Wasm.Expr // Correct slot e.eval t} := do
  let some (⟨term,eq⟩,_) := (e.symbol .linked).run 65536
    | throw "inconclusive: cannot extract scalar expression within symbolic budget"
  unless (Scalar.Term.remaining 4096 [term]).isSome do
    throw "inconclusive: scalar formula exceeds expansion limit"
  let ⟨out,exec,reads⟩ ← lowerTerm slot Wasm.maxExprDepth term
  unless (remaining Wasm.maxExprDepth out 32768).isSome do
    throw "inconclusive: lowered scalar expression exceeds size or depth limit"
  return ⟨out, fun s w known => (exec s w known).trans (congrArg some (eq s).symm), reads⟩

def lowerExpr (slot : String → Option Nat) (e : Scalar.Expr) : Except String Wasm.Expr :=
  (checked slot e).map Subtype.val

private theorem lowerExpr_correct {slot e t} (ok : lowerExpr slot e = .ok t) :
    Correct slot e.eval t := by
  unfold lowerExpr at ok
  cases h : checked slot e with
  | error err => rw [h] at ok; contradiction
  | ok pair =>
    rw [h] at ok
    cases ok
    exact pair.property

theorem lowerExpr_sound {slot e t} (ok : lowerExpr slot e = .ok t)
    (s : Scalar.Env) (w : Wasm.Env) (known : ∀ name i, slot name = some i → w i = s name) :
    t.eval w = some (e.eval s) :=
  (lowerExpr_correct ok).1 s w known

theorem lowerExpr_readsBelow {slot e t limit} (ok : lowerExpr slot e = .ok t)
    (bound : ∀ name i, slot name = some i → i < limit) :
    readsBelow limit t = true :=
  (lowerExpr_correct ok).2 limit bound

end Lorenz.Plugin
