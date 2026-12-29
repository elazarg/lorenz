import Lorenz.ScalarCanonical
import Lorenz.Wasm.Decode

/-!
# Reconstruct a Lorenz word formula from decoded code

A successful reconstruction proves that the machine expression cannot
trap and denotes the returned term for every input. A raw shift with an
unbounded count denotes a shift with an explicit mask. Division needs a
nonzero divisor. We recognize both lazy and eager guarded forms of the
total Lorenz operations. Substitution through
local assignments accounts for shared values and checks dead stores too.
-/
namespace Lorenz.Wasm.Kernel

abbrev Term := Scalar.Term Nat
abbrev Scope := Nat → Term

def Scope.eval (σ : Scope) (env : Env) : Env := fun i => (σ i).eval env

def Scope.put (σ : Scope) (slot : Nat) (t : Term) : Scope :=
  fun i => if i = slot then t else σ i

theorem Scope.eval_put (σ : Scope) (slot : Nat) (t : Term) (env : Env) :
    (σ.put slot t).eval env = store (σ.eval env) slot (t.eval env) := by
  funext i
  simp only [Scope.eval,put,store]
  split <;> rfl

/-- A cheap source bound, used before accepting a raw machine shift. -/
def upper : Term → Nat
  | .lit w => w.toNat
  | .var _ => Scalar.largest
  | .unary .not _ => 1
  | .unary _ _ => Scalar.largest
  | .bin op a b => op.upper (upper a) (upper b)
  | .select _ a b => max (upper a) (upper b)

theorem upper_ok (env : Env) (t : Term) : (t.eval env).toNat ≤ upper t := by
  induction t with
  | lit => exact Nat.le_refl _
  | var => exact Scalar.word_le _
  | unary op x =>
    cases op with
    | not =>
      simp only [Scalar.Term.eval,Scalar.Un.eval,Scalar.flag,upper]
      split <;> decide
    | _ => exact Scalar.word_le _
  | bin op _ _ a b => exact op.bound _ _ a b
  | select _ _ _ _ a b =>
    simp only [Scalar.Term.eval,upper]
    split <;> omega

def meaning : Bin → Scalar.Bin
  | .eq => .eq | .ne => .ne | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .rem => .mod
  | .band => .band | .bor => .bor | .xor => .bxor | .shl => .shl | .shr => .shr

private def nonzero : Term → Bool
  | .lit w => w != 0
  | _ => false

def direct (op : Bin) (b : Term) : Bool :=
  match op with
  | .div | .rem => nonzero b
  | .shl | .shr => upper b < 32
  | _ => true

private theorem direct_ok {op : Bin} {b : Term} (h : direct op b) (env : Env) (a : Word) :
    op.apply a (b.eval env) = some ((meaning op).eval a (b.eval env)) := by
  cases op <;> try rfl
  case div | rem =>
    cases b <;> simp only [direct,nonzero,Bool.false_eq_true,bne_iff_ne] at h <;> try contradiction
    simp only [Bin.apply,Scalar.Term.eval]
    exact ite_eq_right h
  case shl | shr =>
    have lt := Nat.lt_of_le_of_lt (upper_ok env b) (of_decide_eq_true h)
    simp only [Bin.apply,meaning,Scalar.Bin.eval,Nat.mod_eq_of_lt lt,lt,ite_true]

-- The unguarded machine operation can implement a source shift that
-- deliberately masks its count, including counts at or above 32.
private theorem raw_shift_ok (op : Bin) (h : op = .shl ∨ op = .shr) (a b : Word) :
    op.apply a b = some ((meaning op).eval a (b &&& 31)) := by
  have mask : (b &&& 31).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  have lt := Nat.mod_lt b.toNat (by decide : 0 < 32)
  rcases h with rfl | rfl <;> simp only [Bin.apply,meaning,Scalar.Bin.eval,mask,lt,ite_true]

def guardOp (op : Bin) (x y : Expr) : Expr :=
  match op with
  | .div => .branch y (.bin .div x y) (.const 0)
  | .rem => .branch y (.bin .rem x y) x
  | .shl | .shr => .branch (.bin .lt y (.const 32)) (.bin op x y) (.const 0)
  | _ => .bin op x y

private theorem guard_ok (op : Bin) {env : Env} {x y : Expr} {a b : Word}
    (hx : x.eval env = some a) (hy : y.eval env = some b) :
    (guardOp op x y).eval env = some ((meaning op).eval a b) := by
  cases op <;> simp only [guardOp,Expr.eval,hx,hy,bind,Option.bind_some,meaning,Bin.apply]
  case div | rem =>
    by_cases z : b = 0
    · subst b
      simp [Scalar.Bin.eval]
    · rw [ite_eq_right z,ite_eq_right z]
      rfl
  case shl | shr =>
    by_cases small : b.toNat < 32
    · simp [truth,BitVec.lt_def,Scalar.Bin.eval,small,Nat.mod_eq_of_lt small]
    · simp [truth,BitVec.lt_def,Scalar.Bin.eval,small]
  all_goals rfl

/-- Eager division must be safe even on the unselected path. This
implementation clamps a zero divisor to one before the operation. -/
private def divisor (d : Expr) : Expr := .select d (.const 1) (.bin .gt d (.const 1))

private theorem divisor_ok {env : Env} {d : Expr} {b : Word} (hd : d.eval env = some b) :
    (divisor d).eval env = some (if b = 0 then 1 else b) := by
  simp only [divisor,Expr.eval,hd,bind,Option.bind_some,pure,Bin.apply,truth]
  by_cases z : b = 0
  · subst b
    decide
  by_cases g : b > 1
  · simp only [ite_eq_right z,decide_eq_true g,ite_true]
    simp
  · have one : b = 1 := by
      have n : b.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
      simp [BitVec.lt_def] at g
      exact BitVec.eq_of_toNat_eq (show b.toNat = 1 by omega)
    subst b
    decide

private def eagerOp (op : Bin) (x y : Expr) : Expr :=
  match op with
  | .div => .select (.bin .div x (divisor y)) (.const 0) y
  | .rem => .select (.bin .rem x (divisor y)) x y
  | .shl | .shr => .select (.bin op x y) (.const 0) (.bin .lt y (.const 32))
  | _ => .bin op x y

private theorem eager_ok (op : Bin) {env : Env} {x y : Expr} {a b : Word}
    (hx : x.eval env = some a) (hy : y.eval env = some b) :
    (eagerOp op x y).eval env = some ((meaning op).eval a b) := by
  cases op <;> simp only [eagerOp,Expr.eval,hx,hy,divisor_ok hy,bind,Option.bind_some,pure,
    meaning,Bin.apply]
  case div | rem =>
    by_cases z : b = 0
    · subst b
      simp [Scalar.Bin.eval]
    · simp only [ite_eq_right z, Scalar.Bin.eval, Option.bind_some]
  case shl | shr =>
    by_cases small : b.toNat < 32
    · simp [truth,BitVec.lt_def,Scalar.Bin.eval,small,Nat.mod_eq_of_lt small]
    · simp [truth,BitVec.lt_def,Scalar.Bin.eval,small]
  all_goals rfl

private abbrev Represents (σ : Scope) (e : Expr) (t : Term) :=
  ∀ env, e.eval (σ.eval env) = some (t.eval env)

private abbrev Reify (σ : Scope) (e : Expr) :=
  Scalar.Check {t : Term // Represents σ e t}

private def recordTerm {σ : Scope} {e : Expr} (t : Term) (proof : Represents σ e t) : Reify σ e := do
  t.check .linked
  return ⟨t,proof⟩

private def binary {σ : Scope} {x y : Expr} (op : Bin) (rx : Reify σ x) (ry : Reify σ y) :
    Reify σ (.bin op x y) := do
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  if h : direct op b then
    recordTerm (.bin (meaning op) a b) (by
      intro env
      simp only [Expr.eval,ha,hb,bind,Option.bind_some]
      exact direct_ok h _ _)
  else if shift : op = .shl ∨ op = .shr then
    recordTerm (.bin (meaning op) a (.bin .band b (.lit 31))) (by
      intro env
      simp only [Expr.eval,ha,hb,bind,Option.bind_some]
      exact raw_shift_ok op shift _ _)
  else failure

private def conditional {σ : Scope} {c x y : Expr} (rc : Reify σ c) (rx : Reify σ x)
    (ry : Reify σ y) : Reify σ (.branch c x y) := do
  let ⟨test,hc⟩ ← rc
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  recordTerm (.select test a b) (by
    intro env
    simp only [Expr.eval,hc,ha,hb,bind,Option.bind_some,Scalar.Term.eval,bne_iff_ne]
    split <;> simp_all)

private def guarded {σ : Scope} {x y e : Expr} (op : Bin) (rx : Reify σ x) (ry : Reify σ y)
    (h : e = guardOp op x y ∨ e = eagerOp op x y) : Reify σ e := do
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  recordTerm (.bin (meaning op) a b) (by
    intro env
    rcases h with h | h
    · rw [h]
      exact guard_ok op (ha env) (hb env)
    · rw [h]
      exact eager_ok op (ha env) (hb env))

private def strict {σ : Scope} {x y c : Expr} (rx : Reify σ x) (ry : Reify σ y)
    (rc : Reify σ c) : Reify σ (.select x y c) := do
  let ⟨test,hc⟩ ← rc
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  recordTerm (.select test a b) (by
    intro env
    simp only [Expr.eval,hc,ha,hb,bind,Option.bind_some,pure,Scalar.Term.eval,bne_iff_ne]
    split <;> simp_all)

/-- For eager division the original divisor is the test. For a shift it
is the unmasked right operand. Require the entire operation to match,
including the fallback, before replacing it with the Lorenz operator. -/
private def selectBin {σ : Scope} {x d no c : Expr} (op : Bin)
    (rx : Reify σ x) (rd : Reify σ d) (rn : Reify σ no) (rc : Reify σ c) :
    Reify σ (.select (.bin op x d) no c) :=
  let y := if op == .div || op == .rem then c else d
  if h : Expr.select (.bin op x d) no c = eagerOp op x y then
    have ry : Reify σ y := by unfold y; split <;> assumption
    guarded op rx ry (.inr h)
  else strict (binary op rx rd) rn rc

def reify (σ : Scope) : (e : Expr) → Reify σ e
  | .const w => recordTerm (.lit w) (fun _ => rfl)
  | .get i => recordTerm (σ i) (fun _ => rfl)
  | .eqz x => do
    let ⟨t,h⟩ ← reify σ x
    recordTerm (.unary .not t) (by
      intro env
      simp only [Expr.eval,h,Option.map_some]
      rfl)
  | .bin op x y => binary op (reify σ x) (reify σ y)
  | .select (.bin op x d) no c =>
    selectBin op (reify σ x) (reify σ d) (reify σ no) (reify σ c)
  | .select x y c => strict (reify σ x) (reify σ y) (reify σ c)
  | .branch c (.bin op x y) no =>
    if h : Expr.branch c (.bin op x y) no = guardOp op x y then
      guarded op (reify σ x) (reify σ y) (.inl h)
    else conditional (reify σ c) (binary op (reify σ x) (reify σ y)) (reify σ no)
  | .branch c x y => conditional (reify σ c) (reify σ x) (reify σ y)

-- The decoder already enforces these limits. Recheck local reads here
-- because callers may also supply a body directly. Check both arms, even
-- if one is unreachable. Separate fuel prevents a shared expression from
-- making this scope check traverse its entire expansion.
private def reads (slot : Nat) : Nat → Expr → Nat → Option Nat
  | 0, _, _ | _, _, 0 => none
  | _+1, .const _, n+1 => some n
  | _+1, .get i, n+1 => if i < slot then some n else none
  | d+1, .eqz x, n+1 => reads slot d x n
  | d+1, .bin _ x y, n+1 => do reads slot d y (← reads slot d x n)
  | d+1, .select x y c, n+1 | d+1, .branch x y c, n+1 => do
    reads slot d c (← reads slot d y (← reads slot d x n))

/-- Budget expanded instruction occurrences before emission. A shared
expression can appear several times in the final instruction stream. -/
def fitsExpr (slots : Nat) (e : Expr) (nodes : Nat := 32768) : Bool :=
  (reads slots maxExprDepth e nodes).isSome

private theorem reads_ok {slot depth fuel left : Nat} {e : Expr} {a b : Env}
    (ok : reads slot depth e fuel = some left) (agree : ∀ i, i < slot → a i = b i) :
    e.eval a = e.eval b := by
  induction e generalizing depth fuel left <;> cases depth <;> cases fuel <;>
    simp only [reads,bind,Option.bind_eq_some_iff] at ok <;> try contradiction
  · rfl
  · rename_i i _ _
    split at ok
    · exact congrArg some (agree i (by assumption))
    · contradiction
  · rename_i ih _ _
    rw [Expr.eval,Expr.eval,ih ok]
  · rename_i ix iy _ _
    obtain ⟨_,hx,hy⟩ := ok
    rw [Expr.eval,Expr.eval,ix hx,iy hy]
  all_goals
    rename_i ix iy ic _ _
    obtain ⟨_,hx,_,hy,hc⟩ := ok
    rw [Expr.eval,Expr.eval,ix hx,iy hy,ic hc]

/-- Only initialized physical positions have to agree with the symbolic
environment. This permits arbitrary values beyond the current local count. -/
def reifyAt (σ : Scope) (slot : Nat) (e : Expr) : Scalar.Check {t : Term //
    ∀ env actual, (∀ i, i < slot → actual i = σ.eval env i) →
      e.eval actual = some (t.eval env)} := do
  match check : reads slot maxExprDepth e maxCodeBytes with
  | none => failure
  | some _ =>
    let ⟨t,ok⟩ ← reify σ e
    return ⟨t,fun env _ agree => (reads_ok check agree).trans (ok env)⟩

private def expand (σ : Scope) (slot : Nat) : Nat → (b : Body) → Scalar.Check {t : Term //
    ∀ env, b.eval (σ.eval env) slot = some (t.eval env)}
  | _, .ret e => do
    let ⟨t,ht⟩ ← reifyAt σ slot e
    return ⟨t,fun env => ht env _ (fun _ _ => rfl)⟩
  | 0, _ => failure
  | n+1, .save e rest => do
    let ⟨t,ht⟩ ← reifyAt σ slot e
    let ⟨u,hu⟩ ← expand (σ.put slot t) (slot+1) n rest
    return ⟨u,by
      intro env
      simp only [Body.eval,ht env _ (fun _ _ => rfl),bind,Option.bind_some]
      rw [← Scope.eval_put]
      exact hu env⟩
  | n+1, .update i e rest => do
    guard (i < slot)
    let ⟨t,ht⟩ ← reifyAt σ slot e
    let ⟨u,hu⟩ ← expand (σ.put i t) slot n rest
    return ⟨u,by
      intro env
      simp only [Body.eval,ht env _ (fun _ _ => rfl),bind,Option.bind_some]
      rw [← Scope.eval_put]
      exact hu env⟩

def reconstruct (σ : Scope) (slot : Nat) (b : Body) : Scalar.Check {t : Term //
    ∀ env, b.eval (σ.eval env) slot = some (t.eval env)} :=
  expand σ slot maxAssignments b

end Lorenz.Wasm.Kernel
