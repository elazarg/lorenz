import Lorenz.Loan.Alpha

/-!
# Field checks in a stream guard

An OR is zero exactly when every operand is zero. A range check on the
OR of several fields can be distributed across the fields when its limit
is a low-bit mask. Compare the resulting conjunctions in both directions,
including bounds implied by the order of two fields.
-/
namespace Lorenz.Stream.RangeChecks
open Scalar Loan.Alpha

/-- Add one as a natural so the maximum word also qualifies. -/
abbrev LowMask (m : BitVec w) := m.toNat + 1 = 2 ^ (m.toNat + 1).log2

/-- For a low-bit mask, combining fields preserves the upper bound exactly. -/
theorem or_le {m : BitVec w} (mask : LowMask m) (x y : BitVec w) :
    x ||| y ≤ m ↔ x ≤ m ∧ y ≤ m := by
  simp only [BitVec.le_def,BitVec.toNat_or]
  constructor
  · intro h
    exact ⟨Nat.le_trans Nat.left_le_or h,Nat.le_trans Nat.right_le_or h⟩
  · rintro ⟨hx,hy⟩
    have left : x.toNat < m.toNat + 1 := Nat.lt_succ_of_le hx
    have right : y.toNat < m.toNat + 1 := Nat.lt_succ_of_le hy
    rw [mask] at left right
    have h := Nat.or_lt_two_pow left right
    rw [← mask] at h
    exact Nat.le_of_lt_succ h

private inductive Fact where
  | below (x : String) (m : Word)
  | order (x y : String)
  | apart (x : String) (k : Word)
  deriving DecidableEq

private def Fact.holds (env : Env) : Fact → Prop
  | .below x m => env x ≤ m
  | .order x y => env x ≤ env y
  | .apart x k => env x ≠ k

private def Holds (env : Env) (xs : List Fact) := ∀ f ∈ xs, f.holds env

private theorem cons (env : Env) (a : Fact) (xs : List Fact) :
    Holds env (a :: xs) ↔ a.holds env ∧ Holds env xs :=
  List.forall_mem_cons

private def upper (m : Word) : (e : Expr) → (tail : List Fact) →
    Check {out : List Fact // ∀ env, Holds env out ↔ e.eval env ≤ m ∧ Holds env tail}
  | .var x, tail => do
    visit
    return ⟨.below x m :: tail, fun env => cons env _ _⟩
  | .bin .bor a b, tail => do
    visit
    if mask : LowMask m then
      let ⟨t,ht⟩ ← upper m b tail
      let ⟨r,hr⟩ ← upper m a t
      return ⟨r,by
        intro env
        rw [hr,ht]
        change _ ↔ (a.eval env ||| b.eval env) ≤ m ∧ _
        rw [or_le mask,and_assoc]⟩
    else failure
  | _, _ => failure

private def facts : (e : Expr) → (tail : List Fact) →
    Check {out : List Fact // ∀ env, Holds env out ↔ e.eval env = 0#32 ∧ Holds env tail}
  | .bin .bor a b, tail => do
    visit
    let ⟨t,ht⟩ ← facts b tail
    let ⟨r,hr⟩ ← facts a t
    return ⟨r,by
      intro env
      rw [hr,ht]
      change _ ↔ (a.eval env ||| b.eval env) = 0#32 ∧ _
      rw [BitVec.or_eq_zero_iff,and_assoc]⟩
  | .bin .gt a (.lit m), tail | .bin .lt (.lit m) a, tail => do
    visit
    let ⟨r,hr⟩ ← upper m a tail
    return ⟨r,by
      intro env
      rw [hr]
      change _ ↔ flag (m < a.eval env) = 0 ∧ _
      simp [flag]⟩
  | .bin .gt (.var x) (.var y), tail | .bin .lt (.var y) (.var x), tail => do
    visit
    return ⟨.order x y :: tail,by
      intro env
      rw [cons]
      change env x ≤ env y ∧ _ ↔ flag (env y < env x) = 0 ∧ _
      simp [flag]⟩
  | .bin .eq (.var x) (.lit k), tail | .bin .eq (.lit k) (.var x), tail => do
    visit
    return ⟨.apart x k :: tail,by
      intro env
      simp [cons,Fact.holds,Expr.eval,Expr.run,Bin.eval,flag,ne_comm]⟩
  | _, _ => failure

-- Follow a left slot into the other frame. A shadowed right name must
-- be rejected, even if the left entry alone would find a match.
private def partner (x : String) : (ns : Names) → Check {y : String // Ref ns x y}
  | [] => return ⟨x,.free⟩
  | (a,b)::ns => do
    visit
    if h : x = a then return ⟨b,by subst a; exact .here⟩
    else
      let ⟨y,ref⟩ ← partner x ns
      if unbound : y ≠ b then return ⟨y,.tail h unbound ref⟩ else failure

private def renameFact (ns : Names) : (p : Fact) →
    Check {q : Fact // ∀ l r, Matches ns l r → (p.holds l ↔ q.holds r)}
  | .below x m => do
    let ⟨y,k⟩ ← partner x ns
    return ⟨.below y m,fun _ _ h => by rw [Fact.holds,Fact.holds,h _ _ k]⟩
  | .order x y => do
    let ⟨a,i⟩ ← partner x ns
    let ⟨b,j⟩ ← partner y ns
    return ⟨.order a b,fun _ _ h => by rw [Fact.holds,Fact.holds,h _ _ i,h _ _ j]⟩
  | .apart x m => do
    let ⟨y,k⟩ ← partner x ns
    return ⟨.apart y m,fun _ _ h => by rw [Fact.holds,Fact.holds,h _ _ k]⟩

private def rename (ns : Names) : (xs : List Fact) →
    Check {ys : List Fact // ∀ l r, Matches ns l r → (Holds l xs ↔ Holds r ys)}
  | [] => return ⟨[],fun _ _ _ => by simp [Holds]⟩
  | x::xs => do
    let ⟨y,h⟩ ← renameFact ns x
    let ⟨ys,t⟩ ← rename ns xs
    return ⟨y::ys,fun l r k => by rw [cons,cons,h l r k,t l r k]⟩

private def supports (xs : List Fact) (p : Fact) : Bool :=
  decide (p ∈ xs) || match p with
    | .below x m => xs.any fun
      | .order a b => decide (x = a ∧ Fact.below b m ∈ xs)
      | _ => false
    | _ => false

private theorem supports_ok {xs : List Fact} {p : Fact} (ok : supports xs p)
    {env : Env} (h : Holds env xs) : p.holds env := by
  unfold supports at ok
  rcases Bool.or_eq_true_iff.mp ok with direct | extra
  · exact h p (of_decide_eq_true direct)
  cases p with
  | below x m =>
    obtain ⟨q,hq,link⟩ := List.any_eq_true.mp extra
    cases q with
    | order a b =>
      obtain ⟨rfl,bound⟩ := of_decide_eq_true link
      exact BitVec.le_trans (h _ hq) (h _ bound)
    | _ => contradiction
  | _ => contradiction

/-- For each goal charge the direct search, an order scan and at most
one extra membership search per order constraint. No recursive closure. -/
private def implies (xs ys : List Fact) :
    Check (PLift (∀ env, Holds env xs → Holds env ys)) := do
  let orders := xs.countP fun | .order .. => true | _ => false
  let work := ys.length * xs.length * (2 + orders)
  let fuel ← get
  guard (work ≤ fuel)
  set (fuel-work)
  if ok : ys.all (supports xs) then
    return ⟨fun _ h p mem => supports_ok (List.all_eq_true.mp ok p mem) h⟩
  else failure

/-- Compare the truth of two branch guards in corresponding frames.
Assignments, indices and other value contexts retain exact word checks. -/
def compare (ns : Names) (a b : Expr) : Check (PLift (∀ l r, Matches ns l r →
    (a.eval l != 0) = (b.eval r != 0))) := do
  let ⟨x,hx⟩ ← facts a []
  let ⟨y,hy⟩ ← facts b []
  let ⟨z,hz⟩ ← rename ns x
  let ⟨forward⟩ ← implies z y
  let ⟨reverse⟩ ← implies y z
  return ⟨by
    intro l r h
    have eq : Holds l x ↔ Holds r y := (hz _ _ h).trans ⟨forward _,reverse _⟩
    rw [hx,hy] at eq
    have empty (e : Env) : Holds e [] := by simp [Holds]
    simp only [empty,and_true] at eq
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,bne_iff_ne]
    exact not_congr eq⟩

end Lorenz.Stream.RangeChecks
