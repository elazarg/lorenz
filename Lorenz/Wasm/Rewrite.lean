import Lorenz.Wasm.Algebra

/-!
# Checking equality of word computations

Normalize terms on either side of a proposed rewrite. All equalities here
are for BitVec 32, including overflow, zero divisors and large shifts.
Failure to find a common form carries no inequivalence claim.
-/
namespace Lorenz.Wasm.Kernel

private def offset (a : Term) (d : Word) : Term :=
  if d = 0 then a else .bin .add a (.lit d)

private theorem offset_ok (env : Env) (a : Term) (d : Word) :
    (offset a d).eval env = a.eval env + d := by
  unfold offset
  split
  · subst d; simp
  · rfl

private def add (x : Term) (c : Word) : Term :=
  match x with
  | .bin .add a (.lit d) => offset a (d+c)
  | _ => offset x c

private theorem add_ok (env : Env) (x : Term) (c : Word) :
    (add x c).eval env = x.eval env + c := by
  unfold add
  split
  · simp only [offset_ok,Scalar.Term.eval,Scalar.Bin.eval,BitVec.add_assoc]
  · exact offset_ok ..

private def factor (op : Scalar.Bin) (x : Term) (d : Word) : Term :=
  let k := d.toNat.log2
  if k < 32 ∧ d.toNat = 2^k then
    match op with
    | .div => .bin .shr x (.lit (BitVec.ofNat 32 k))
    | .mod => .bin .band x (.lit (BitVec.ofNat 32 (2^k-1)))
    | _ => .bin op x (.lit d)
  else .bin op x (.lit d)

private theorem factor_ok (env : Env) (op : Scalar.Bin) (x : Term) (d : Word) :
    (factor op x d).eval env = op.eval (x.eval env) d := by
  simp only [factor]
  split
  · rename_i h
    generalize d.toNat.log2 = k at h ⊢
    have small : k < 32 := h.1
    have value : d.toNat = 2^k := h.2
    have cap : 2^k - 1 < 2^32 := by have := d.isLt; omega
    have bound : k < 2^32 := by omega
    split
    · simp only [Scalar.Term.eval, Scalar.Bin.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
        small,ite_true]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,value]
    · apply BitVec.eq_of_toNat_eq
      simp only [Scalar.Term.eval, Scalar.Bin.eval, BitVec.toNat_and,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt cap,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_umod]
      rw [value]
    · rfl
  · rfl

private def masks (a b : Term) : Term :=
  match a,b with
  | .bin .band x (.lit u), .bin .band y (.lit v) =>
    if x = y then .bin .band x (.lit (u ||| v)) else .bin .bor a b
  | _,_ => .bin .bor a b

private theorem masks_ok (env : Env) (a b : Term) :
    (masks a b).eval env = a.eval env ||| b.eval env := by
  unfold masks
  split
  · split
    · rename_i eq
      rw [eq]
      exact BitVec.and_or_distrib_left
    · rfl
  · rfl

private def un (op : Scalar.Un) (x : Term) : Term :=
  match x with
  | .lit w => .lit (op.eval w)
  | _ => match op with
    | .neg => .bin .sub (.lit 0) x
    | .bnot => .bin .bxor x (.lit (BitVec.allOnes 32))
    | .not => .bin .eq x (.lit 0)

private theorem un_ok (env : Env) (op : Scalar.Un) (x : Term) :
    (un op x).eval env = op.eval (x.eval env) := by
  unfold un
  split
  · rfl
  · cases op
    · exact BitVec.zero_sub _
    · exact BitVec.xor_allOnes
    · rfl

private def arithmetic (op : Scalar.Bin) (x y : Term) : Term :=
  match x,y with
  | .lit u,.lit v => .lit (op.eval u v)
  | _,.lit d => match op with
    | .add => add x d
    | .sub => add x (-d)
    | .shl | .shr => if d.toNat < 32 then .bin op x y else .lit 0
    | .div | .mod => factor op x d
    | _ => .bin op x y
  | _,_ => if op = .bor then masks x y else .bin op x y

private theorem arithmetic_ok (env : Env) (op : Scalar.Bin) (x y : Term) :
    (arithmetic op x y).eval env = op.eval (x.eval env) (y.eval env) := by
  unfold arithmetic
  split
  · rfl
  · split
    · exact add_ok ..
    · rw [add_ok]
      exact (BitVec.sub_eq_add_neg ..).symm
    · split <;> simp_all only [Scalar.Term.eval,Scalar.Bin.eval,ite_true,ite_false]
    · split <;> simp_all only [Scalar.Term.eval,Scalar.Bin.eval,ite_true,ite_false]
    · exact factor_ok ..
    · exact factor_ok ..
    · rfl
  · split
    · subst op
      exact masks_ok ..
    · rfl

private def choose (c x y : Term) : Term :=
  if x = y then x
  else if c = .bin .le x y then .bin .min x y
  else if c = .bin .le y x then .bin .max y x
  else match c with
    | .lit v => if v = 0 then y else x
    | _ => .select c x y

private theorem choose_ok (env : Env) (c x y : Term) :
    (choose c x y).eval env = (if c.eval env != 0 then x.eval env else y.eval env) := by
  unfold choose
  split
  · subst y
    simp
  split
  · subst c
    simp only [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag]
    split <;> rename_i h <;> simp [h]
  split
  · subst c
    simp only [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag]
    split <;> rename_i h <;> simp [h]
  split
  · split <;> simp_all [Scalar.Term.eval]
  · rfl

/-- Normalize both a source formula and a reconstructed target. -/
def simplify : Term → Term
  | .lit x => .lit x
  | .var i => .var i
  | .unary op x => un op (simplify x)
  | .bin op x y => arithmetic op (simplify x) (simplify y)
  | .select c x y => choose (simplify c) (simplify x) (simplify y)

theorem simplify_ok (t : Term) (env : Env) : (simplify t).eval env = t.eval env := by
  induction t <;> simp_all only [simplify,Scalar.Term.eval,un_ok,arithmetic_ok,choose_ok]

def same (x y : Term) : Bool :=
  if x = y then true else
  let a := simplify x
  let b := simplify y
  if a = b then true else (Affine.same a b || a.agrees b) || Algebra.same a b

theorem same_sound {x y : Term} (h : same x y) (env : Env) : x.eval env = y.eval env := by
  unfold same at h
  split at h
  · subst y
    rfl
  rw [← simplify_ok x env,← simplify_ok y env]
  simp only at h
  split at h
  · rename_i eq
    rw [eq]
  · simp only [Bool.or_eq_true] at h
    rcases h with (ha | hc) | hr
    · exact Affine.same_sound ha env
    · exact Scalar.Term.agrees_sound hc env
    · exact Algebra.same_sound hr env

end Lorenz.Wasm.Kernel
