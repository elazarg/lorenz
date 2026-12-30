import Lorenz.Wasm.Affine
import Lorenz.Wasm.Range

/-!
# Bounded case analysis for word optimizations

A single comparison can explain several optimizer decisions. For example,
while `x < d`, a division by `d` vanishes, a remainder becomes the dividend
and a loop may stop at its first guard. Reduce the two terms under the
same hypothesis and prove the residual equations on every case. This
checker runs only after the cheaper forms of equality have failed.
-/
namespace Lorenz.Wasm.Kernel.Algebra

private def relates (o : Ordering) (a b : Word) : Prop :=
  match o with
  | .lt => a < b
  | .eq => a = b
  | .gt => b < a

private theorem relates_swap {o : Ordering} {a b : Word} (h : relates o a b) :
    relates o.swap b a := by
  cases o with
  | eq => exact Eq.symm h
  | _ => exact h

private inductive Fact
  | any
  | bound (i : Nat) (r : Range)
  | order (i j : Nat) (o : Ordering)

private def Holds (env : Env) : Fact → Prop
  | .any => True
  | .bound i r => r.Contains (env i)
  | .order i j o => relates o (env i) (env j)

private def bounds (k : Nat) : Fact → Range
  | .bound i r => if k = i then r else .any
  | .order _ j .lt => if k = j then ⟨1,Scalar.largest⟩ else .any
  | .order i _ .gt => if k = i then ⟨1,Scalar.largest⟩ else .any
  | _ => .any

variable {env : Env} {p : Fact}

private theorem bounds_ok (h : Holds env p) (k : Nat) : (bounds k p).Contains (env k) := by
  unfold bounds
  split
  · split
    · subst k; exact h
    · exact Range.any_ok _
  · split
    · subst k
      simp only [Holds,relates,BitVec.lt_def] at h
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h,Scalar.word_le _⟩
    · exact Range.any_ok _
  · split
    · subst k
      simp only [Holds,relates,BitVec.lt_def] at h
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h,Scalar.word_le _⟩
    · exact Range.any_ok _
  · exact Range.any_ok _

-- Track both ends, particularly the lower bound on a quotient.
private def span (p : Fact) : Term → Range
  | .var i => bounds i p
  | .lit n => .literal n
  | .bin .div a (.lit n) =>
    let x := span p a
    ⟨x.lo / n.toNat,x.hi / n.toNat⟩
  | .bin .mod _ (.lit n) => if 0 < n.toNat then .upper (n.toNat - 1) else .any
  | _ => .any

private theorem span_ok (h : Holds env p) (t : Term) : (span p t).Contains (t.eval env) := by
  fun_induction span p t
  · exact bounds_ok h _
  · exact Range.lit_ok _
  · rename_i _ _ ih
    exact ⟨Nat.div_le_div_right ih.1,Nat.div_le_div_right ih.2⟩
  · rename_i pos
    exact Range.upper_ok (Nat.le_sub_one_of_lt (Nat.mod_lt _ pos))
  all_goals exact Range.any_ok _

private def constant (p : Fact) (t : Term) : Term :=
  match (span p t).single with
  | some w => .lit w
  | none => t

private theorem constant_ok (h : Holds env p) (t : Term) :
    (constant p t).eval env = t.eval env := by
  unfold constant
  split
  · exact (Range.single_ok (span_ok h _) (by assumption)).symm
  · rfl

-- Multiply the divisors in Nat. Overflow means a quotient of zero.
private def divide (a : Term) (d : Word) : Term :=
  match a with
  | .bin .div x (.lit c) =>
    let m := c.toNat * d.toNat
    if m < 2^32 then .bin .div x (.lit (BitVec.ofNat 32 m)) else .lit 0
  | _ => .bin .div a (.lit d)

private theorem divide_ok (env : Env) (a : Term) (d : Word) :
    (divide a d).eval env = a.eval env / d := by
  unfold divide
  split
  · rename_i x c
    dsimp only
    split
    · rename_i lt
      apply BitVec.eq_of_toNat_eq
      simp only [Scalar.Term.eval,Scalar.Bin.eval,BitVec.toNat_udiv,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt lt,Nat.div_div_eq_div_mul]
    · rename_i ge
      apply BitVec.eq_of_toNat_eq
      simp only [Scalar.Term.eval,Scalar.Bin.eval,BitVec.toNat_udiv,Nat.div_div_eq_div_mul]
      exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (x.eval env).isLt (Nat.le_of_not_gt ge))).symm
  · rfl

private def ordered (o : Ordering) (a b : Term) : Scalar.Bin → Term
  | .lt => .lit (Scalar.flag (o == .lt))
  | .ge => .lit (Scalar.flag (o != .lt))
  | .gt => .lit (Scalar.flag (o == .gt))
  | .le => .lit (Scalar.flag (o != .gt))
  | .eq => .lit (Scalar.flag (o == .eq))
  | .ne => .lit (Scalar.flag (o != .eq))
  | .min => if o = .gt then b else a
  | .max => if o = .gt then a else b
  | op => .bin op a b

private theorem ordered_ok (a b : Term) (op : Scalar.Bin) {o : Ordering}
    (h : relates o (a.eval env) (b.eval env)) :
    (ordered o a b op).eval env = op.eval (a.eval env) (b.eval env) := by
  cases o
  · change a.eval env < b.eval env at h
    have bad : ¬b.eval env ≤ a.eval env := Nat.not_le_of_gt h
    have bad' : ¬b.eval env < a.eval env := Nat.not_lt_of_ge (Nat.le_of_lt h)
    cases op <;> first | rfl | simp [ordered,Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,
      h,BitVec.le_of_lt h,BitVec.ne_of_lt h,bad,bad']
  · change a.eval env = b.eval env at h
    cases op <;> first | rfl | simp [ordered,Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,h]
  · change b.eval env < a.eval env at h
    have bad : ¬a.eval env ≤ b.eval env := Nat.not_le_of_gt h
    have bad' : ¬a.eval env < b.eval env := Nat.not_lt_of_ge (Nat.le_of_lt h)
    cases op <;> first | rfl | simp [ordered,Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,
      h,BitVec.le_of_lt h,(BitVec.ne_of_lt h).symm,bad,bad']

private def subtract (x y : Term) : Term :=
  match y with
  | .bin .mul (.bin .div t d) k =>
      if x = t ∧ d = k then .bin .mod x d else .bin .sub x y
  | _ => .bin .sub x y

private theorem subtract_ok (env : Env) (x y : Term) :
    (subtract x y).eval env = x.eval env - y.eval env := by
  unfold subtract
  split
  · split
    · rename_i t d k eq
      obtain ⟨rfl,rfl⟩ := eq
      symm
      apply BitVec.sub_eq_iff_eq_add.mpr
      apply BitVec.eq_of_toNat_eq
      simp only [Scalar.Term.eval, Scalar.Bin.eval,BitVec.toNat_add,BitVec.toNat_umod,
        BitVec.toNat_mul,BitVec.toNat_udiv,Nat.add_mod_mod]
      rw [Nat.mul_comm,Nat.mod_add_div,Nat.mod_eq_of_lt (x.eval env).isLt]
    · rfl
  · rfl

private def basic (p : Fact) (op : Scalar.Bin) (x y : Term) : Term :=
  let normal := Scalar.Term.bin op x y
  match op with
  | .eq => if (span p y).hi < (span p x).lo then .lit 0 else normal
  | .lt =>
    if (span p x).hi < (span p y).lo then .lit 1
    else if (span p y).hi ≤ (span p x).lo then .lit 0 else normal
  | .min => if (span p x).hi ≤ (span p y).lo then x else normal
  | .div => match y with
    | .lit d => divide x d
    | _ => normal
  | .mod => if (span p x).hi < (span p y).lo then x else normal
  | .band => if y = .lit 31 ∧ (span p x).hi < 32 then x else normal
  | .shl | .shr => if 32 ≤ (span p y).lo then .lit 0 else normal
  | .sub => subtract x y
  | .add => if x = .lit 0 then y else if y = .lit 0 then x else normal
  | _ => normal

private theorem basic_ok (h : Holds env p) (op : Scalar.Bin) (x y : Term) :
    (basic p op x y).eval env = op.eval (x.eval env) (y.eval env) := by
  obtain ⟨xl,xh⟩ := span_ok h x
  obtain ⟨yl,yh⟩ := span_ok h y
  have lt : (span p x).hi < (span p y).lo → x.eval env < y.eval env := by
    rw [BitVec.lt_def]
    omega
  unfold basic
  dsimp only
  split
  · split
    · have ne : x.eval env ≠ y.eval env := by intro e; rw [e] at xl; omega
      simp [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,ne]
    · rfl
  · split
    · rename_i yes
      simp [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,lt yes]
    split
    · have no : ¬x.eval env < y.eval env := by rw [BitVec.lt_def]; omega
      simp [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,no]
    · rfl
  · split
    · have yes : x.eval env ≤ y.eval env := by rw [BitVec.le_def]; omega
      simp only [Scalar.Bin.eval,yes,ite_true]
    · rfl
  · split
    · exact divide_ok ..
    · rfl
  · split
    · rename_i yes
      exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (lt yes)).symm
    · rfl
  · split
    · rename_i yes
      rw [yes.1]
      apply BitVec.eq_of_toNat_eq
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt xh yes.2)).symm.trans
        (Nat.and_two_pow_sub_one_eq_mod (x.eval env).toNat 5).symm
    · rfl
  · split
    · have no : ¬(y.eval env).toNat < 32 := by omega
      simp only [Scalar.Term.eval,Scalar.Bin.eval,no,ite_false]
    · rfl
  · split
    · have no : ¬(y.eval env).toNat < 32 := by omega
      simp only [Scalar.Term.eval,Scalar.Bin.eval,no,ite_false]
    · rfl
  · exact subtract_ok ..
  · split
    · subst x; simp [Scalar.Bin.eval,Scalar.Term.eval]
    split
    · subst y; simp [Scalar.Bin.eval,Scalar.Term.eval]
    · rfl
  · rfl

private def binary (p : Fact) (op : Scalar.Bin) (a b : Term) : Term :=
  match p,a,b with
  | _,.lit x,.lit y => .lit (op.eval x y)
  | .order i j o,.var m,.var n =>
    if i = m ∧ j = n then ordered o a b op
    else if i = n ∧ j = m then ordered o.swap a b op
    else basic p op a b
  | _,_,_ => basic p op a b

private theorem binary_ok (h : Holds env p) (op : Scalar.Bin) (a b : Term) :
    (binary p op a b).eval env = op.eval (a.eval env) (b.eval env) := by
  unfold binary
  split
  · rfl
  · split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ordered_ok _ _ _ h
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ordered_ok _ _ _ (relates_swap h)
    · exact basic_ok h ..
  · exact basic_ok h ..

private def choose (p : Fact) (c x y : Term) : Term :=
  if 0 < (span p c).lo then x
  else if (span p c).hi = 0 then y
  else if x = y then x
  else if c = .bin .lt x y then basic p .min x y
  else .select c x y

private theorem choose_ok (h : Holds env p) (c x y : Term) :
    (choose p c x y).eval env = (if c.eval env != 0 then x.eval env else y.eval env) := by
  unfold choose
  split
  · rename_i pos
    rw [ite_eq_left (bne_iff_ne.mpr (Range.of_pos (span_ok h _) pos))]
  split
  · rename_i zero
    simp [Range.of_zero (span_ok h _) zero]
  split
  · rename_i same
    simp [same]
  split
  · subst c
    rw [basic_ok h]
    by_cases lt : x.eval env < y.eval env
    · simp [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,lt,BitVec.le_of_lt lt]
    · simp [Scalar.Term.eval,Scalar.Bin.eval,Scalar.flag,lt]
      intro le
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.lt_def] at lt
      rw [BitVec.le_def] at le
      omega
  · rfl

private def reduce (p : Fact) : Term → Term
  | .lit w => .lit w
  | .var i => constant p (.var i)
  | .unary op a => .unary op (reduce p a)
  | .bin op a b => constant p (binary p op (reduce p a) (reduce p b))
  | .select c x y => choose p (reduce p c) (reduce p x) (reduce p y)

private theorem reduce_ok (h : Holds env p) (t : Term) : (reduce p t).eval env = t.eval env := by
  induction t <;> simp_all only [reduce,constant_ok h,binary_ok h,choose_ok h,Scalar.Term.eval]

private inductive Cut
  | threshold (i n : Nat)
  | compare (i j : Nat)

-- The choice of case heuristic is outside the soundness argument.
private def cut : Term → Option Cut
  | .select (.var i) _ _ => some (.threshold i 1)
  | .bin .eq (.var i) (.lit n) => if n = 0 then some (.threshold i 1) else none
  | .bin .eq (.bin .div (.var i) (.lit d)) (.lit n) =>
    if n = 0 then some (.threshold i d.toNat) else none
  | .bin .lt (.var i) (.lit n) => some (.threshold i n.toNat)
  | .bin op (.var i) (.var j) =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .min | .max => some (.compare i j)
    | _ => none
  | .select c x y => cut c <|> cut x <|> cut y
  | .bin _ x y => cut x <|> cut y
  | .unary _ x => cut x
  | _ => none

private def simple (a b : Term) := if a = b then true else Affine.same a b

private def aligned (a b : Term) :=
  if simple a b then true else
  match a,b with
  | .bin op x y,.bin other u v => op == other && simple x u && simple y v
  | _,_ => false

private abbrev Equal (x y : Term) := ∀ env, x.eval env = y.eval env

private theorem simple_ok {a b : Term} (h : simple a b) : Equal a b := by
  unfold simple at h
  split at h
  · subst b; intro; rfl
  · exact Affine.same_sound h

private theorem aligned_ok {a b : Term} (h : aligned a b) : Equal a b := by
  unfold aligned at h
  split at h
  · exact simple_ok (by assumption)
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,one⟩,two⟩ := h
    intro env
    rw [Scalar.Term.eval,Scalar.Term.eval,simple_ok one env,simple_ok two env]
  · contradiction

private theorem liftEq {x y : Term} (h : Holds env p) (eq : Equal (reduce p x) (reduce p y)) :
    x.eval env = y.eval env := by
  rw [← reduce_ok h x,← reduce_ok h y,eq]

private abbrev Proof (x y : Term) := Option {_left : Nat // Equal x y}

-- Each child receives only the remaining budget. This makes the bound
-- global across branches, including branches with many nested tests.
private def prove : Nat → Nat → (x y : Term) → Proof x y
  | 0,_,_,_ => none
  | depth+1,fuel,x,y => do
    let work := x.nodes + y.nodes
    guard (work ≤ fuel)
    if ok : aligned x y then return ⟨fuel - work,aligned_ok ok⟩
    -- Rewrites made under this case are permanent in the child. Each new
    -- case proof quantifies over all environments, so discarding the old
    -- assumption can only make the search less complete.
    let under := fun (n : Nat) (p : Fact) => prove depth n (reduce p x) (reduce p y)
    match ← cut x <|> cut y with
    | .threshold i n =>
      let lo ← under (fuel - work) (.bound i ⟨0,n-1⟩)
      let hi ← under lo.val (.bound i ⟨n,Scalar.largest⟩)
      return ⟨hi.val,fun env => by
        by_cases h : (env i).toNat < n
        · exact liftEq (p := .bound i ⟨0,n-1⟩) ⟨Nat.zero_le _,Nat.le_sub_one_of_lt h⟩ lo.property
        · exact liftEq (p := .bound i ⟨n,Scalar.largest⟩)
            ⟨Nat.le_of_not_gt h,Scalar.word_le _⟩ hi.property⟩
    | .compare i j =>
      let lt ← under (fuel - work) (.order i j .lt)
      let eq ← under lt.val (.order i j .eq)
      let gt ← under eq.val (.order i j .gt)
      return ⟨gt.val,fun env => by
        rcases Nat.lt_trichotomy (env i).toNat (env j).toNat with h|h|h
        · exact liftEq (p := .order i j .lt) h lt.property
        · exact liftEq (p := .order i j .eq) (BitVec.eq_of_toNat_eq h) eq.property
        · exact liftEq (p := .order i j .gt) h gt.property⟩

-- Proving two children separately avoids the Cartesian product of their
-- cases. Ask the existing equality checker on two fresh slots whether the
-- operator allows interchanging its operands.
private def swap (op : Scalar.Bin) : Bool :=
  (Scalar.Term.bin op (.var 0) (.var 1)).agrees (.bin op (.var 1) (.var 0))

private theorem swap_ok {op : Scalar.Bin} (h : swap op) (a b : Word) :
    op.eval a b = op.eval b a :=
  Scalar.Term.agrees_sound h (fun i => if i = 0 then a else b)

private def check (fuel : Nat) (a b : Term) := (prove 16 fuel a b).isSome

private theorem check_ok {fuel : Nat} {a b : Term} (h : check fuel a b) : Equal a b :=
  ((prove 16 fuel a b).get h).property

private def separate (x y : Term) : Bool :=
  match x,y with
  | .bin op a b,.bin other c d => op == other &&
    ((check 16384 a c && check 16384 b d) ||
     (swap op && check 16384 a d && check 16384 b c))
  | _,_ => false

private theorem separate_ok {x y : Term} (h : separate x y) : Equal x y := by
  unfold separate at h
  split at h
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    intro env
    rcases h with ⟨rfl,(⟨l,r⟩|⟨⟨rev,l⟩,r⟩)⟩
    · rw [Scalar.Term.eval,Scalar.Term.eval,check_ok l env,check_ok r env]
    · rw [Scalar.Term.eval,Scalar.Term.eval,check_ok l env,check_ok r env,swap_ok rev]
  · contradiction

/-- Admit at most 8,192 expanded input nodes. Search has 16 levels, a
65,536-node allowance across whole-term cases and up to four independent
16,384-node probes for matching operands. Any miss is inconclusive. -/
def same (x y : Term) : Bool :=
  if Affine.fits 8192 [x,y] then
    let a := reduce .any x
    let b := reduce .any y
    separate a b || check 65536 a b
  else false

theorem same_sound {x y : Term} (h : same x y) (env : Env) : x.eval env = y.eval env := by
  unfold same at h
  split at h
  · simp only [Bool.or_eq_true] at h
    apply liftEq (p := .any) trivial
    exact h.elim separate_ok check_ok
  · contradiction

end Lorenz.Wasm.Kernel.Algebra
