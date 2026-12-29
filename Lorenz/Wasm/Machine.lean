import Std

/-!
# A small executable WebAssembly target

A decoded expression is a tree of postfix instructions leaving one i32.
Each child of an instruction can use the stack above the previous operands.
An `if` pops its test *before* entering either nested block. A `select`
requires all three operands. Division by zero traps and shifts mask the
count, unlike the corresponding Lorenz operators.

`eval` is used by the compiler proofs. `run` executes on an explicit value
stack, charging one unit per instruction and checking the available stack
and labels. `funded` connects the two, including the untouched stack tail.
-/
namespace Lorenz.Wasm

abbrev Word := BitVec 32
abbrev Env := Nat → Word

def truth (b : Bool) : Word := if b then 1 else 0

inductive Bin where
  | eq | ne | lt | gt | le | ge
  | add | sub | mul | div | rem | band | bor | xor | shl | shr
  deriving DecidableEq, Repr

def Bin.apply (op : Bin) (a b : Word) : Option Word :=
  match op with
  | .eq => some (truth (a == b))
  | .ne => some (truth (a != b))
  | .lt => some (truth (a < b))
  | .gt => some (truth (a > b))
  | .le => some (truth (a ≤ b))
  | .ge => some (truth (a ≥ b))
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .div => if b = 0 then none else some (a / b)
  | .rem => if b = 0 then none else some (a % b)
  | .band => some (a &&& b)
  | .bor => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => some (a <<< (b.toNat % 32))
  | .shr => some (a >>> (b.toNat % 32))

inductive Expr where
  | const (w : Word)
  | get (i : Nat)
  | eqz (x : Expr)
  | bin (op : Bin) (x y : Expr)
  | select (x y c : Expr)
  | branch (c x y : Expr)
  deriving DecidableEq, Repr

def Expr.eval (env : Env) : Expr → Option Word
  | .const w => some w
  | .get i => some (env i)
  | .eqz x => (x.eval env).map fun v => truth (v == 0)
  | .bin op x y => do op.apply (← x.eval env) (← y.eval env)
  | .select x y c => do
    let a ← x.eval env
    let b ← y.eval env
    return if (← c.eval env) = 0 then b else a
  | .branch c x y => do
    if (← c.eval env) = 0 then y.eval env else x.eval env

structure Cost where
  ops : Nat
  stack : Nat
  control : Nat
  deriving DecidableEq, Repr

def Cost.unary (x : Cost) : Cost := {x with ops := x.ops + 1}

def Cost.binary (x y : Cost) : Cost :=
  ⟨x.ops + y.ops + 1, max x.stack (y.stack + 1), max x.control y.control⟩

def Cost.select (x y c : Cost) : Cost :=
  ⟨x.ops + y.ops + c.ops + 1, max (max x.stack (y.stack + 1)) (c.stack + 2),
    max (max x.control y.control) c.control⟩

def Cost.branch (c x y : Cost) : Cost :=
  ⟨c.ops + 1 + max x.ops y.ops, max c.stack (max x.stack y.stack),
    max c.control (max x.control y.control + 1)⟩

def Cost.enter (c k : Cost) : Cost :=
  ⟨c.ops + 1 + k.ops, max c.stack k.stack, max c.control (k.control + 1)⟩

def Cost.join (a b : Cost) : Cost :=
  ⟨max a.ops b.ops,max a.stack b.stack,max a.control b.control⟩

def Cost.Le (a b : Cost) : Prop :=
  a.ops ≤ b.ops ∧ a.stack ≤ b.stack ∧ a.control ≤ b.control

namespace Cost
variable {x x' y y' c c' : Cost}

theorem Le.refl (x : Cost) : x.Le x := by simp [Le]
theorem Le.trans (h : x.Le y) (g : y.Le c) : x.Le c := by unfold Le at *; omega
theorem Le.unary (h : x.Le x') : x.unary.Le x'.unary := by simp only [Le,Cost.unary] at *; omega
theorem Le.binary (h : x.Le x') (g : y.Le y') : (x.binary y).Le (x'.binary y') := by
  simp only [Le,Cost.binary] at *; omega
theorem Le.select (h : x.Le x') (g : y.Le y') (f : c.Le c') :
    (x.select y c).Le (x'.select y' c') := by simp only [Le,Cost.select] at *; omega
theorem Le.enter (f : c.Le c') (g : x.Le x') : (c.enter x).Le (c'.enter x') := by
  simp only [Le,Cost.enter] at *; omega
theorem Le.left (h : x.Le x') (y : Cost) : x.Le (x'.join y) := by
  simp only [Le,join] at *; omega
theorem Le.right (h : y.Le y') (x : Cost) : y.Le (x.join y') := by
  simp only [Le,join] at *; omega

end Cost

def Expr.cost : Expr → Cost
  | .const _ | .get _ => ⟨1,1,0⟩
  | .eqz x => x.cost.unary
  | .bin _ x y => x.cost.binary y.cost
  | .select x y c => x.cost.select y.cost c.cost
  | .branch c x y => c.cost.branch x.cost y.cost

/-- Count only instructions on the selected path, including both inputs
to an eager selection. This is used only on nontrapping evaluations. -/
def Expr.spent (env : Env) : Expr → Cost
  | .const _ | .get _ => ⟨1,1,0⟩
  | .eqz x => (x.spent env).unary
  | .bin _ x y => (x.spent env).binary (y.spent env)
  | .select x y c => (x.spent env).select (y.spent env) (c.spent env)
  | .branch c x y => (c.spent env).enter
    (if c.eval env = some 0 then y.spent env else x.spent env)

theorem Expr.spent_le (env : Env) (e : Expr) : (e.spent env).Le e.cost := by
  induction e with
  | const | get => exact .refl _
  | eqz _ ih => exact ih.unary
  | bin _ _ _ x y => exact x.binary y
  | select _ _ _ x y c => exact x.select y c
  | branch c x y hc hx hy =>
    change ((c.spent env).enter _).Le (c.cost.enter (x.cost.join y.cost))
    apply hc.enter
    split
    · exact hy.right _
    · exact hx.left _

abbrev Stack := List Word
abbrev State := Stack × Nat

private def push (cap : Nat) (s : Stack) (fuel : Nat) (w : Word) : Option State :=
  if s.length < cap ∧ 0 < fuel then some (w :: s,fuel - 1) else none

def Expr.run (env : Env) (cap : Nat) : Expr → Stack → Nat → Nat → Option State
  | .const w, s, n, _ => push cap s n w
  | .get i, s, n, _ => push cap s n (env i)
  | .eqz x, s, n, d => do
    let (v :: rest, k+1) ← x.run env cap s n d | none
    return (truth (v == 0) :: rest,k)
  | .bin op x y, s, n, d => do
    let (t,m) ← x.run env cap s n d
    let (b :: a :: rest, k+1) ← y.run env cap t m d | none
    return ((← op.apply a b) :: rest,k)
  | .select x y c, s, n, d => do
    let (t,m) ← x.run env cap s n d
    let (u,l) ← y.run env cap t m d
    let (test :: b :: a :: rest,k+1) ← c.run env cap u l d | none
    return ((if test = 0 then b else a) :: rest,k)
  | .branch _ _ _, _, _, 0 => none
  | .branch c x y, s, n, d+1 => do
    let (test :: rest,k+1) ← c.run env cap s n (d+1) | none
    if test = 0 then y.run env cap rest k d else x.run env cap rest k d

theorem Expr.funded_path {env : Env} {e : Expr} {w : Word} (h : e.eval env = some w)
    (s : Stack) (n cap d : Nat) (steps : (e.spent env).ops ≤ n)
    (space : s.length + (e.spent env).stack ≤ cap) (labels : (e.spent env).control ≤ d) :
    ∃ left, e.run env cap s n d = some (w :: s,left) ∧ n = left + (e.spent env).ops := by
  induction e generalizing s n d w with
  | const a | get a =>
    cases h
    simp only [spent] at steps space ⊢
    exact ⟨n-1,by simp [run,push,show s.length < cap by omega,show 0 < n by omega],by omega⟩
  | eqz x ih =>
    simp only [spent,Cost.unary] at steps space labels ⊢
    simp only [eval, Option.map_eq_some_iff] at h
    obtain ⟨v,hv,rfl⟩ := h
    obtain ⟨_|k,eq,le⟩ := ih hv s n d (by omega) space labels
    · omega
    exact ⟨k,by simp [run,eq],by omega⟩
  | bin op x y ix iy =>
    simp only [spent,Cost.binary] at steps space labels ⊢
    simp only [eval,bind,Option.bind_eq_some_iff] at h
    obtain ⟨a,hx,b,hy,ok⟩ := h
    obtain ⟨m,mx,f⟩ := ix hx s n d (by omega) (by omega) (by omega)
    obtain ⟨_|k,my,g⟩ := iy hy (a :: s) m d (by omega)
      (by simp only [List.length_cons]; omega) (by omega)
    · omega
    exact ⟨k,by simp [run,mx,my,ok],by omega⟩
  | select x y c ix iy ic =>
    simp only [spent,Cost.select] at steps space labels ⊢
    simp only [eval,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨a,hx,b,hy,v,hc,rfl⟩ := h
    obtain ⟨m,mx,f⟩ := ix hx s n d (by omega) (by omega) (by omega)
    obtain ⟨l,my,g⟩ := iy hy (a :: s) m d (by omega)
      (by simp only [List.length_cons]; omega) (by omega)
    obtain ⟨_|k,mc,i⟩ := ic hc (b :: a :: s) l d (by omega)
      (by simp only [List.length_cons]; omega) (by omega)
    · omega
    exact ⟨k,by simp [run,mx,my,mc],by omega⟩
  | branch c x y ic ix iy =>
    simp only [eval,bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,hc,ok⟩ := h
    simp only [spent,Cost.enter,hc,Option.some.injEq] at steps space labels ⊢
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨_|k,mc,i⟩ := ic hc s n (d+1) (by omega) (by omega) (by omega)
      · omega
      split at ok
      · rename_i zero
        simp only [zero,ite_true] at steps space labels ⊢
        obtain ⟨l,eq,f⟩ := iy ok s k d (by omega) (by omega) (by omega)
        exact ⟨l,by simp [run,mc,zero,eq],by omega⟩
      · rename_i nonzero
        simp only [nonzero,ite_false] at steps space labels ⊢
        obtain ⟨l,eq,f⟩ := ix ok s k d (by omega) (by omega) (by omega)
        exact ⟨l,by simp [run,mc,eq]; intro h; exact (nonzero h).elim,by omega⟩

theorem Expr.funded {env : Env} {e : Expr} {w : Word} (h : e.eval env = some w)
    (s : Stack) (n cap d : Nat) (steps : e.cost.ops ≤ n)
    (space : s.length + e.cost.stack ≤ cap) (labels : e.cost.control ≤ d) :
    ∃ left, e.run env cap s n d = some (w :: s,left) ∧ n ≤ left + e.cost.ops := by
  obtain ⟨o,t,c⟩ := spent_le env e
  obtain ⟨left,exec,eq⟩ := funded_path h s n cap d (by omega) (by omega) (by omega)
  exact ⟨_,exec,by omega⟩

end Lorenz.Wasm
