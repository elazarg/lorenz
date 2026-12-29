import V.ScalarExact
import V.Wasm.Function

/-!
# Reconstruct a V word formula from decoded code

A successful reconstruction proves that the machine expression cannot
trap and denotes the returned term for every input. A raw shift needs a
strict count bound. Division needs a nonzero divisor. We also recognize
guarded implementations of the total V operations. Substitution through
local assignments accounts for shared values and checks dead stores too.
-/
namespace V.Wasm.Kernel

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

private abbrev Represents (σ : Scope) (e : Expr) (t : Term) :=
  ∀ env, e.eval (σ.eval env) = some (t.eval env)

private abbrev Reify (σ : Scope) (e : Expr) :=
  Scalar.Check {t : Term // Represents σ e t}

private def admit {σ : Scope} {e : Expr} (t : Term) (proof : Represents σ e t) : Reify σ e := do
  t.check .linked
  return ⟨t,proof⟩

private def binary {σ : Scope} {x y : Expr} (op : Bin) (rx : Reify σ x) (ry : Reify σ y) :
    Reify σ (.bin op x y) := do
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  if h : direct op b then
    admit (.bin (meaning op) a b) (by
      intro env
      simp only [Expr.eval,ha,hb,bind,Option.bind_some]
      exact direct_ok h _ _)
  else failure

private def conditional {σ : Scope} {c x y : Expr} (rc : Reify σ c) (rx : Reify σ x)
    (ry : Reify σ y) : Reify σ (.branch c x y) := do
  let ⟨test,hc⟩ ← rc
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  admit (.select test a b) (by
    intro env
    simp only [Expr.eval,hc,ha,hb,bind,Option.bind_some,Scalar.Term.eval,bne_iff_ne]
    split <;> simp_all)

private def guarded {σ : Scope} {c x y no : Expr} (op : Bin) (rx : Reify σ x) (ry : Reify σ y)
    (h : Expr.branch c (.bin op x y) no = guardOp op x y) :
    Reify σ (.branch c (.bin op x y) no) := do
  let ⟨a,ha⟩ ← rx
  let ⟨b,hb⟩ ← ry
  admit (.bin (meaning op) a b) (by
    intro env
    rw [h]
    exact guard_ok op (ha env) (hb env))

def reify (σ : Scope) : (e : Expr) → Reify σ e
  | .const w => admit (.lit w) (fun _ => rfl)
  | .get i => admit (σ i) (fun _ => rfl)
  | .eqz x => do
    let ⟨t,h⟩ ← reify σ x
    admit (.unary .not t) (by
      intro env
      simp only [Expr.eval,h,Option.map_some]
      rfl)
  | .bin op x y => binary op (reify σ x) (reify σ y)
  | .select x y c => do
    let ⟨test,hc⟩ ← reify σ c
    let ⟨a,ha⟩ ← reify σ x
    let ⟨b,hb⟩ ← reify σ y
    admit (.select test a b) (by
      intro env
      simp only [Expr.eval,hc,ha,hb,bind,Option.bind_some,pure,Scalar.Term.eval,bne_iff_ne]
      split <;> simp_all)
  | .branch c (.bin op x y) no =>
    if h : Expr.branch c (.bin op x y) no = guardOp op x y then
      guarded op (reify σ x) (reify σ y) h
    else conditional (reify σ c) (binary op (reify σ x) (reify σ y)) (reify σ no)
  | .branch c x y => conditional (reify σ c) (reify σ x) (reify σ y)

def reconstruct (σ : Scope) (slot : Nat) : (b : Body) → Scalar.Check {t : Term //
    ∀ env, b.eval (σ.eval env) slot = some (t.eval env)}
  | .ret e => reify σ e
  | .save e rest => do
    let ⟨t,ht⟩ ← reify σ e
    let ⟨u,hu⟩ ← reconstruct (σ.put slot t) (slot+1) rest
    return ⟨u,by
      intro env
      simp only [Body.eval,ht,bind,Option.bind_some]
      rw [← Scope.eval_put]
      exact hu env⟩

end V.Wasm.Kernel
