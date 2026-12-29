import Std

/-!
# A small executable WebAssembly target

A decoded expression is a tree of postfix instructions leaving one i32.
Each child of an instruction can use the stack above the previous operands.
An `if` pops its test *before* entering either nested block. A `select`
requires all three operands. Division by zero traps and shifts mask the
count, unlike the corresponding V operators.

`eval` is used by the compiler proofs. `run` executes on an explicit value
stack, charging one unit per instruction and checking the available stack
and labels. `funded` connects the two, including the untouched stack tail.
-/
namespace V.Wasm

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

def Expr.cost : Expr → Cost
  | .const _ | .get _ => ⟨1,1,0⟩
  | .eqz x => x.cost.unary
  | .bin _ x y => x.cost.binary y.cost
  | .select x y c => x.cost.select y.cost c.cost
  | .branch c x y => c.cost.branch x.cost y.cost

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

theorem Expr.funded {env : Env} {e : Expr} {w : Word} (h : e.eval env = some w)
    (s : Stack) (n cap d : Nat) (steps : e.cost.ops ≤ n)
    (space : s.length + e.cost.stack ≤ cap) (labels : e.cost.control ≤ d) :
    ∃ left, e.run env cap s n d = some (w :: s,left) ∧ n ≤ left + e.cost.ops := by
  induction e generalizing s n d w with
  | const a | get a =>
    cases h
    simp only [cost] at steps space ⊢
    exact ⟨n-1,by simp [run,push,show s.length < cap by omega,show 0 < n by omega],by omega⟩
  | eqz x ih =>
    simp only [cost,Cost.unary] at steps space labels ⊢
    simp only [eval, Option.map_eq_some_iff] at h
    obtain ⟨v,hv,rfl⟩ := h
    obtain ⟨_|k,eq,le⟩ := ih hv s n d (by omega) space labels
    · omega
    exact ⟨k,by simp [run,eq],by omega⟩
  | bin op x y ix iy =>
    simp only [cost,Cost.binary] at steps space labels ⊢
    simp only [eval,bind,Option.bind_eq_some_iff] at h
    obtain ⟨a,hx,b,hy,ok⟩ := h
    obtain ⟨m,mx,f⟩ := ix hx s n d (by omega) (by omega) (by omega)
    obtain ⟨_|k,my,g⟩ := iy hy (a :: s) m d (by omega)
      (by simp only [List.length_cons]; omega) (by omega)
    · omega
    exact ⟨k,by simp [run,mx,my,ok],by omega⟩
  | select x y c ix iy ic =>
    simp only [cost,Cost.select] at steps space labels ⊢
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
    simp only [cost,Cost.branch] at steps space labels ⊢
    simp only [eval,bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,hc,ok⟩ := h
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨_|k,mc,i⟩ := ic hc s n (d+1) (by omega) (by omega) (by omega)
      · omega
      split at ok
      · rename_i zero
        obtain ⟨l,eq,f⟩ := iy ok s k d (by omega) (by omega) (by omega)
        exact ⟨l,by simp [run,mc,zero,eq],by omega⟩
      · rename_i nonzero
        obtain ⟨l,eq,f⟩ := ix ok s k d (by omega) (by omega) (by omega)
        exact ⟨l,by simp [run,mc,eq]; intro h; exact (nonzero h).elim,by omega⟩

end V.Wasm
