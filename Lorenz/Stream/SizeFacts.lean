import Lorenz.Stream.Preserve

/-!
# Tracking words with a known upper bound

A checked reader length or parameter starts the analysis. Assignment
and branching can propagate the bound to private countdowns. Both
step and scratch proofs use these same facts.
-/
namespace Lorenz.Stream.SizeFacts
open Scalar

abbrev Keys := List String

def Tracks (keys : Keys) (n : Nat) (f : Frame) :=
  ∀ x ∈ keys, (f.env x).toNat ≤ n

variable {keys : Keys} {n : Nat} {f : Frame}

/-- An absent length reads as zero. A present length fits even if the
word conversion truncated it. Word parameters can have arbitrary values. -/
theorem start {names params args rs} (fresh : ∀ x ∈ keys, x ∉ params)
    (hr : ∀ xs ∈ rs, List.length xs ≤ n) : Tracks keys n (Frame.start names params rs args) := by
  intro y hy
  unfold Frame.env
  cases z : (Frame.start names params rs args).vars.lookup y with
  | none => exact Nat.zero_le _
  | some w =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp z
    have mem : (y,w) ∈ (Frame.start names params rs args).vars := by rw [eq]; simp
    rcases List.mem_append.mp mem with h | h
    · exact absurd (List.of_mem_zip h).1 (fresh _ hy)
    · obtain ⟨⟨name,xs⟩,inList,eq⟩ := List.mem_map.mp h
      cases eq
      exact Nat.le_trans (Nat.mod_le _ _) (hr xs (List.of_mem_zip inList).2)

private def binary (a b : Bool) : Bin → Bool
  | .min | .band => a || b
  | .max => a && b
  | .div | .mod | .shr => a
  | _ => false

private theorem binary_ok (op : Bin) (x y : Word) {a b : Bool}
    (hx : a = true → x.toNat ≤ n) (hy : b = true → y.toNat ≤ n) (ok : binary a b op = true) :
    (op.eval x y).toNat ≤ n := by
  apply Nat.le_trans (op.bound _ _ (Nat.le_refl _) (Nat.le_refl _))
  cases op <;> simp only [binary, Bin.upper, Bool.or_eq_true, Bool.and_eq_true] at ok ⊢
    <;> try contradiction
  all_goals first
    | exact hx ok
    | exact Nat.max_le.mpr ⟨hx ok.1, hy ok.2⟩
    | exact ok.elim (fun h => Nat.le_trans (Nat.min_le_left ..) (hx h))
        (fun h => Nat.le_trans (Nat.min_le_right ..) (hy h))

private def small (keys : Keys) : Expr → Bool
  | .lit w => w == 0
  | .var name => keys.contains name
  | .bin op a b => binary (small keys a) (small keys b) op
  | .select _ a b => small keys a && small keys b
  | _ => false

private theorem small_ok (h : Tracks keys n f) (e : Expr) (he : small keys e = true) :
    (e.eval f.env).toNat ≤ n := by
  cases e with
  | lit w =>
    have : w = 0 := eq_of_beq he
    subst w; exact Nat.zero_le _
  | var name => exact h _ (List.contains_iff_mem.mp he)
  | bin op a b => exact binary_ok op _ _ (small_ok h a) (small_ok h b) he
  | select t a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
    simp only [Expr.eval,Expr.run]
    split
    · exact small_ok h a ha
    · exact small_ok h b hb
  | _ => contradiction

private def dropKey (keys : Keys) (x : String) := keys.filter (· != x)

def assign (keys : Keys) (x : String) (e : Expr) :=
  if small keys e then x :: dropKey keys x else dropKey keys x

theorem assigned (x : String) (e : Expr) (h : Tracks keys n f) :
    Tracks (assign keys x e) n (f.write x (e.eval f.env)) := by
  intro y hy
  rw [Frame.env_write]
  by_cases eq : y = x
  · subst y
    simp only [ite_true]
    apply small_ok h
    unfold assign at hy
    split at hy
    · assumption
    · simp [dropKey] at hy
  · rw [ite_eq_right eq]
    apply h
    unfold assign at hy
    split at hy <;> simp_all [dropKey]

def entering (keys : Keys) : Test → Keys
  | .probe _ _ key => dropKey keys key
  | _ => keys

theorem chosen (g : Test) (rs : Readers) (h : Tracks keys n f) :
    Tracks (entering keys g) n ((g.choose rs f).elim id id) := by
  cases g with
  | probe i e x =>
    intro y hy
    obtain ⟨mem,diff⟩ := List.mem_filter.mp hy
    simp only [Test.choose]
    split
    · simp only [Sum.elim_inl,id_eq,Frame.env_write,ite_eq_right (bne_iff_ne.mp diff)]
      exact h y mem
    · exact h y mem
  | _ => simp only [Test.choose]; split <;> exact h

/-- Keep only the facts whose variables the block cannot update. -/
theorem retained (b : Block) (rs : Readers) (h : Tracks keys n f) :
    Tracks (keys.filter (fun x => b.preserves x)) n (Fold.exec rs b f) := by
  intro x hx
  obtain ⟨mem,same⟩ := List.mem_filter.mp hx
  rw [b.env_eq x rs f same]
  exact h x mem

variable {names params : List String} {i : Nat}

private theorem lookup {x : String} (args : List Word) (rest : List (String × Word))
    (arg : i < args.length) (hit : params.idxOf? x = some i) :
    ((params.zip args ++ rest).lookup x).getD 0 = args[i]?.getD 0 := by
  induction params generalizing args i with
  | nil => simp at hit
  | cons p ps ih =>
    cases args with
    | nil => simp at arg
    | cons a as =>
      rw [List.idxOf?_cons] at hit
      by_cases same : p = x
      · subst p
        simp at hit
        simp [← hit]
      · rw [ite_eq_right (by simpa using same)] at hit
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hit
        simp only [List.zip_cons_cons,List.cons_append,List.lookup_cons,
          beq_eq_false_iff_ne.mpr (Ne.symm same),List.getElem?_cons_succ]
        exact ih as (by simpa using arg) hj

theorem parameter {x : String} (hit : params.idxOf? x = some i) (rs : Readers)
    (args : List Word) (arg : i < args.length) :
    Tracks [x] (args[i]?.getD 0).toNat (Frame.start names params rs args) := by
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  unfold Frame.env Frame.start
  rw [lookup args _ arg hit]
  exact Nat.le_refl _

end Lorenz.Stream.SizeFacts
