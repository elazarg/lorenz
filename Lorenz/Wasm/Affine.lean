import Lorenz.Wasm.Reify

/-!
# Comparing affine word expressions

Collect the difference of two expressions with all coefficients in
`BitVec 32`. A literal contributes to the coefficient of the constant one.
An operation outside the fragment becomes a single atom. This allows, for
example, a repeated mask to cancel without any assumption about its value.
Only the empty difference establishes equality.
-/
namespace Lorenz.Wasm.Kernel.Affine

private abbrev Terms := List (Term × Word)

private def value (env : Env) : Terms → Word
  | [] => 0
  | (t,c) :: rest => c * t.eval env + value env rest

private def entry (a : Term) (k : Word) (rest : Terms) : Terms :=
  if k = 0 then rest else (a,k) :: rest

private theorem entry_ok (env : Env) (a : Term) (k : Word) (rest : Terms) :
    value env (entry a k rest) = k * a.eval env + value env rest := by
  unfold entry
  split
  · subst k
    simp
  · rfl

private def insert (a : Term) (k : Word) : Terms → Terms
  | [] => entry a k []
  | (b,m) :: rest =>
    if a = b then entry a (k + m) rest else (b,m) :: insert a k rest

private theorem insert_ok (env : Env) (a : Term) (k : Word) (xs : Terms) :
    value env (insert a k xs) = k * a.eval env + value env xs := by
  induction xs with
  | nil => exact entry_ok ..
  | cons head rest ih =>
    obtain ⟨b,m⟩ := head
    rw [insert]
    split
    · subst b
      rw [entry_ok,BitVec.add_mul,value,BitVec.add_assoc]
    · rw [value,ih,value]
      ac_rfl

/-- Push scales down to the leaves. A nested chain of scales visits each
child once. Guard large shifts before constructing the power of two. -/
private def collect : Term → Word → Terms → Terms
  | .lit w,k,s => insert (.lit 1) (k * w) s
  | .unary .neg a,k,s => collect a (-k) s
  | .bin .add a b,k,s => collect a k (collect b k s)
  | .bin .sub a b,k,s => collect a k (collect b (-k) s)
  | .bin .mul (.lit w) a,k,s => collect a (k * w) s
  | .bin .mul a (.lit w),k,s => collect a (k * w) s
  | .bin .shl a (.lit n),k,s =>
    if n.toNat < 32 then collect a (k * BitVec.twoPow 32 n.toNat) s else s
  | a,k,s => insert a k s

private theorem collect_ok (env : Env) (t : Term) (k : Word) (s : Terms) :
    value env (collect t k s) = k * t.eval env + value env s := by
  fun_induction collect t k s
  all_goals simp_all [insert_ok,Scalar.Term.eval,Scalar.Bin.eval,Scalar.Un.eval,
    -BitVec.mul_twoPow_eq_shiftLeft,BitVec.twoPow_mul_eq_shiftLeft,BitVec.mul_add,
    BitVec.mul_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    <;> ac_rfl

/-- Count expanded nodes before comparing any atoms. Use a work list so a
shared or deeply nested input can exhaust the limit without expanding
the entire tree. Insertion takes quadratic time in the worst case. -/
def fits : Nat → List Term → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, t :: ts =>
    match t with
    | .lit _ | .var _ => fits n ts
    | .unary _ x => fits n (x :: ts)
    | .bin _ x y => fits n (x :: y :: ts)
    | .select c x y => fits n (c :: x :: y :: ts)

def same (a b : Term) : Bool :=
  fits 4096 [a,b] && (collect a 1 (collect b (-1) [])).isEmpty

theorem same_sound {a b : Term} (h : same a b) (env : Env) : a.eval env = b.eval env := by
  simp only [same,Bool.and_eq_true,List.isEmpty_iff] at h
  have eq := congrArg (value env) h.2
  rw [collect_ok,collect_ok,value,BitVec.neg_mul] at eq
  have diff : a.eval env - b.eval env = 0 := by simpa [BitVec.sub_eq_add_neg] using eq
  simpa using BitVec.sub_eq_iff_eq_add.mp diff

end Lorenz.Wasm.Kernel.Affine
