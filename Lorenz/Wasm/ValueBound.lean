import Lorenz.Wasm.Analyze

/-!
# Bounds on successful i32 results

A store only sees the result of a successful evaluation. Use the ordinary
analyzer first. If a possible trap or a lost correlation defeats that
proof, keep intervals for the values that do reach the store. For example,
a mask can still constrain a quotient whose divisor might be zero.
-/
namespace Lorenz.Wasm.Expr

variable {ρ : Domain} {env : Env} {x y e : Expr} {a b v : Word}

/-- The lowering of `min(x, y)` repeats both operands in the test. -/
private def minOf (x : Expr) : Expr → Bool
  | .select u y t => decide (u = x ∧ t = .bin .le x y)
  | _ => false

/-- Subtracting this minimum can never wrap, even for an unknown `y`. -/
private theorem sub_min_le (hx : x.eval env = some a) (hy : y.eval env = some b)
    (ok : minOf x y) : (a - b).toNat ≤ a.toNat := by
  suffices le : b ≤ a by
    rw [BitVec.toNat_sub_of_le le]
    exact Nat.sub_le ..
  cases y <;> try contradiction
  case select u z t =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    cases hz : z.eval env with
    | none => simp [eval,hx,hz] at hy
    | some c =>
      by_cases h : a ≤ c <;> simp [eval,hx,hz,Bin.apply,truth,h] at hy <;>
        subst b <;> simp only [BitVec.le_def] at * <;> omega

/-- Reuse the binary transfer functions. Lost facts become full i32
ranges locally, so enclosing operations may still prove a bound.
The fallback makes one structural pass without retrying `analyze`. -/
private def successful (ρ : Domain) : Expr → Range
  | .const w => .literal w
  | .get i => ρ i
  | .eqz x => (successful ρ x).eqz
  | .bin op x y =>
    if op = .sub ∧ minOf x y then .upper (successful ρ x).hi
    else (Range.binary op (successful ρ x) (successful ρ y)).getD .any
  | .select x y _ | .branch _ x y => (successful ρ x).join (successful ρ y)

private theorem join_ok {r t : Range} (one : r.Contains v ∨ t.Contains v) :
    (r.join t).Contains v := by
  simp only [Range.join,Range.Contains] at *
  omega

private theorem successful_ok (given : ρ.Models env) (value : e.eval env = some v) :
    (successful ρ e).Contains v := by
  induction e generalizing v with
  | const w => cases value; exact Range.lit_ok _
  | get i => cases value; exact given i
  | eqz x ih =>
    obtain ⟨a,hx,rfl⟩ := Option.map_eq_some_iff.mp value
    exact Range.eqz_ok (ih hx)
  | bin op x y ix iy =>
    simp only [eval,bind,Option.bind_eq_some_iff] at value
    obtain ⟨a,hx,b,hy,eq⟩ := value
    rw [successful]
    split
    · next h =>
      obtain ⟨rfl,ok⟩ := h
      cases eq
      exact Range.upper_ok (Nat.le_trans (sub_min_le hx hy ok) (ix hx).2)
    · cases h : Range.binary op (successful ρ x) (successful ρ y) with
      | none => exact Range.any_ok _
      | some r =>
        obtain ⟨w,hw,within⟩ := Range.binary_ok (ix hx) (iy hy) h
        cases hw.symm.trans eq
        exact within
  | select x y c ix iy _ =>
    simp only [eval,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at value
    obtain ⟨a,hx,b,hy,k,_,rfl⟩ := value
    apply join_ok
    split
    · exact .inr (iy hy)
    · exact .inl (ix hx)
  | branch c x y _ ix iy =>
    obtain ⟨k,_,result⟩ := Option.bind_eq_some_iff.mp value
    apply join_ok
    split at result
    · exact .inr (iy result)
    · exact .inl (ix result)

/-- Check an inclusive upper bound. This test alone does not exclude traps. -/
def fitsValue (ρ : Domain) (limit : Nat) (e : Expr) : Bool :=
  (e.analyze ρ).any (·.range.hi ≤ limit) || decide ((successful ρ e).hi ≤ limit)

theorem fitsValue_ok {limit : Nat} (given : ρ.Models env)
    (ok : e.fitsValue ρ limit) (value : e.eval env = some v) : v.toNat ≤ limit := by
  rcases Bool.or_eq_true_iff.mp ok with exactBound | fallback
  · cases h : e.analyze ρ with
    | none => rw [h] at exactBound; contradiction
    | some q =>
      rw [h] at exactBound
      obtain ⟨_,eq,within,_⟩ := analyze_sound h given
      cases eq.symm.trans value
      exact Nat.le_trans within.2 (of_decide_eq_true exactBound)
  · exact Nat.le_trans (successful_ok given value).2 (of_decide_eq_true fallback)

end Lorenz.Wasm.Expr
