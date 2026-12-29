import Lorenz.Gpu.Launch

/-!
# Lane-level semantics for the gfx90a integer map fragment

An instruction group computes the global index, optionally masks the
last group, or forms a 64-bit byte address. The straight-line ALU uses
unsigned 32-bit values and the low result of multiply-add. Relate that
ALU to the checked word expressions already used for WebAssembly. No
WebAssembly stack or instruction cost applies on the GPU.
-/
namespace Lorenz.Gpu.Native
open Scalar (Word)

inductive Index where
  | shiftOr (bits : Nat)
  | mulAdd (width : Nat)
  deriving DecidableEq, Repr

def Index.width : Index → Nat
  | .shiftOr k => 2 ^ k
  | .mulAdd n => n

def Index.eval (group thread : Word) : Index → Word
  | .shiftOr k => (group <<< k) ||| thread
  | .mulAdd w => group * BitVec.ofNat 32 w + thread

variable {s : Shape}

def Index.id (i : Index) (l : Lane s) :=
  i.eval (BitVec.ofNat 32 l.group.val) (BitVec.ofNat 32 l.thread.val)

theorem Index.exact (i : Index) (w : i.width = s.threads) (l : Lane s) :
    i.id l = l.rawIndex := by
  cases i with
  | mulAdd n =>
    change n = s.threads at w
    subst n
    rfl
  | shiftOr k =>
    change 2^k = s.threads at w
    have localLt : l.thread.val < 2^k := w.symm ▸ l.thread.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [id,eval,Lane.rawIndex,← w,BitVec.toNat_or,BitVec.toNat_shiftLeft,
      BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    rw [← Nat.or_mod_two_pow (a := l.group.val % 2^32 * 2^k) (b := l.thread.val)]
    rw [Nat.mul_comm (l.group.val % 2^32) (2^k)]
    rw [← Nat.two_pow_add_eq_or_of_lt localLt,Nat.mul_comm (2^k)]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- The address pair uses a low addition and a high addition with carry. -/
def pairAdd (x y : BitVec 64) : BitVec 64 :=
  let B := 2^32
  let lo := x.toNat % B + y.toNat % B
  let hi := x.toNat / B + y.toNat / B + lo / B
  BitVec.ofNat 64 (lo % B + B * hi)

theorem pairAdd_eq (x y : BitVec 64) : pairAdd x y = x + y := by
  apply BitVec.eq_of_toNat_eq
  rw [pairAdd, BitVec.toNat_ofNat, BitVec.toNat_add]
  congr 1
  omega

def address (i : Index) (r : Region s) (l : Lane s) :=
  pairAdd (BitVec.ofNat 64 r.base) ((i.id l).setWidth 64 <<< 2)

theorem address_eq (i : Index) (w : i.width = s.threads) (r : Region s) (l : Lane s) :
    address i r l = r.address l := by
  rw [address, pairAdd_eq, i.exact w, Region.address, ← BitVec.twoPow_mul_eq_shiftLeft,
      BitVec.mul_comm (BitVec.twoPow 64 2)]
  rfl

inductive Op where
  | add | sub | mul | band | bor | xor | shl | shr | lt | eq | ne
  deriving DecidableEq, Repr

def Op.apply (a b : Word) : Op → Word
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .band => a &&& b
  | .bor => a ||| b
  | .xor => a ^^^ b
  | .shl => a <<< (b.toNat % 32)
  | .shr => a >>> (b.toNat % 32)
  | .lt => Wasm.truth (a < b)
  | .eq => Wasm.truth (a == b)
  | .ne => Wasm.truth (a != b)

def Op.toBin : Op → Wasm.Bin
  | .add => .add | .sub => .sub | .mul => .mul
  | .band => .band | .bor => .bor | .xor => .xor | .shl => .shl | .shr => .shr
  | .lt => .lt | .eq => .eq | .ne => .ne

theorem Op.equiv (op : Op) (x y : Word) :
    op.toBin.apply x y = some (op.apply x y) := by cases op <;> rfl

/-- Registers have been resolved into an expression. `mask` combines a
comparison with a conditional mask. `incIf` consumes the comparison bit
as carry-in and discards the carry-out. `mad` discards the high output. -/
inductive Alu where
  | arg (index : Nat)
  | lit (w : Word)
  | bin (op : Op) (left right : Alu)
  | mask (bound : Word) (count value : Alu)
  | incIf (equal : Bool) (base x y : Alu)
  | extreme (greatest : Bool) (left right : Alu)
  | mad (x y z : Alu)
  deriving DecidableEq, Repr

def Alu.eval (env : Wasm.Env) : Alu → Word
  | .arg i => env i
  | .lit w => w
  | .bin op x y => op.apply (x.eval env) (y.eval env)
  | .mask n x y => if x.eval env < n then y.eval env else 0
  | .incIf equal base x y =>
    let bit := if equal then x.eval env == y.eval env else x.eval env != y.eval env
    let sum := (base.eval env).setWidth 33 + (if bit then 1 else 0)
    sum.setWidth 32
  | .extreme greatest x y =>
    let a := x.eval env
    let b := y.eval env
    if a ≤ b then (if greatest then b else a) else (if greatest then a else b)
  | .mad x y z =>
    let result := (x.eval env).setWidth 64 * (y.eval env).setWidth 64 + (z.eval env).setWidth 64
    result.setWidth 32

def Alu.expr : Alu → Wasm.Expr
  | .arg i => .get i
  | .lit w => .const w
  | .bin op x y => .bin op.toBin x.expr y.expr
  | .mask n x y => .select y.expr (.const 0) (.bin .lt x.expr (.const n))
  | .incIf equal base x y =>
    .bin .add base.expr (.bin (if equal then .eq else .ne) x.expr y.expr)
  | .extreme greatest x y =>
    let c := Wasm.Expr.bin .le x.expr y.expr
    if greatest then .select y.expr x.expr c else .select x.expr y.expr c
  | .mad x y z => .bin .add (.bin .mul x.expr y.expr) z.expr

theorem Alu.equiv (v : Alu) (env : Wasm.Env) :
    v.expr.eval env = some (v.eval env) := by
  induction v with
  | arg | lit => rfl
  | bin op x y hx hy =>
    simp only [expr,Wasm.Expr.eval,hx,hy,bind,Option.bind_some,eval,Op.equiv]
  | mask n x y hx hy =>
    simp only [expr,Wasm.Expr.eval,hx,hy,bind,Option.bind_some,pure,Wasm.Bin.apply,eval,Wasm.truth]
    by_cases h : x.eval env < n <;> simp [h]
  | incIf equal base x y hb hx hy =>
    simp only [expr,Wasm.Expr.eval,hb,hx,hy,bind,Option.bind_some,eval]
    rw [BitVec.setWidth_add _ _ (by decide)]
    cases equal <;> by_cases h : x.eval env = y.eval env <;> simp [Wasm.Bin.apply,Wasm.truth,h]
  | extreme greatest x y hx hy =>
    cases greatest <;> by_cases h : x.eval env ≤ y.eval env <;>
      simp [expr,Wasm.Expr.eval,hx,hy,Wasm.Bin.apply,eval,Wasm.truth,h]
  | mad x y z hx hy hz =>
    simp only [expr,Wasm.Expr.eval,hx,hy,hz,bind,Option.bind_some,Wasm.Bin.apply,eval]
    rw [BitVec.setWidth_add _ _ (by decide),BitVec.setWidth_mul _ _ (by decide)]
    simp

end Lorenz.Gpu.Native
