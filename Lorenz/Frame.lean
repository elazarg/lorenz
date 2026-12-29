import Lorenz.Interface
import Lorenz.Trace

/-!
# Lifting a resource law from primitives to shaped programs

A product combines the totals of its live owners. A branch contributes
only the selected execution. Its authority check covers both arms.
The proof applies even to a run that exceeds the available resources.
-/
namespace Lorenz.Static
open Store

/-- Totals of two disjoint pieces of a linear context. -/
def Account.Totals.add (x y : Totals) : Totals where
  size := x.size + y.size
  cells := x.cells + y.cells
  held := x.held + y.held
  phi := x.phi + y.phi
  units := fun tag => x.units tag + y.units tag
  owners := fun tag => x.owners tag + y.owners tag
  capacity := x.capacity + y.capacity

theorem Account.Totals.add_comm (x y : Totals) : x.add y = y.add x := by
  simp only [add, Nat.add_comm]

theorem Account.Totals.add_assoc (x y z : Totals) : (x.add y).add z = x.add (y.add z) := by
  simp only [add, Nat.add_assoc]

/-- The relation sees the input and output totals, charge, ordered
events and permission to run inside a pool. All obligations are proofs. -/
structure FrameLaw
    (R : Account.Totals → Account.Totals → Usage → List Event → Bool → Prop) : Prop where
  tick : ∀ a n, R a a (.tick n) [] true
  seq : ∀ {a b c u v xs ys l r}, R a b u xs l → R b c v ys r →
    R a c (u.seq v) (xs ++ ys) (l && r)
  frame : ∀ {a b u xs l}, R a b u xs l → ∀ t, R (a.add t) (b.add t) u xs l
  invoke : ∀ {a b u xs l}, R a b u xs l → R a b u.invoke xs l
  weaken : ∀ {a b u xs l r}, R a b u xs l → (r = true → l = true) → R a b u xs r

theorem Shape.frame {α β : Type} {i : Account α} {j : Account β} {p : Prog Op α β}
    (h : Shape i j p) {R} (law : FrameLaw R)
    (prim : ∀ {A B : Type} (op : Op A B) (x : A) (n : Nat),
      R ((inputSize op).totals x) ((outputSize op).totals (sem op x n).1)
        (sem op x n).2 ((Prog.prim op).history sem observe x n) ((Prog.prim op).allowed .pool))
    (a : α) (s : Nat) :
    R (i.totals a) (j.totals (p.run sem a s).1) (p.run sem a s).2
      (p.history sem observe a s) (p.allowed .pool) := by
  have wire {x y : Account.Totals} (same : x = y) : R x y .zero [] true :=
    same ▸ law.tick x 0
  induction h generalizing s with
  | skip | unit | ununit | inl | inr => exact wire rfl
  | tick => exact law.tick _ _
  | @swap _ _ i j => exact wire ((i.totals a.1).add_comm (j.totals a.2))
  | @assoc _ _ _ i j k =>
    exact wire ((i.totals a.1.1).add_assoc (j.totals a.1.2) (k.totals a.2))
  | dist =>
    obtain ⟨x,y⟩ := a
    cases x <;> exact wire rfl
  | prim op => exact prim op a s
  | seq _ _ ih ik => exact law.seq (ih _ _) (ik _ _)
  | @first _ _ _ _ _ _ k _ ih => exact law.frame (ih a.1 s) (k.totals a.2)
  | branch _ _ ih ik =>
    cases a with
    | inl x => exact law.weaken (ih x s) fun ok => (Bool.and_eq_true_iff.mp ok).1
    | inr x => exact law.weaken (ik x s) fun ok => (Bool.and_eq_true_iff.mp ok).2
  | @loop _ body n _ _ ih =>
    induction n generalizing a s with
    | zero => exact law.weaken (law.tick _ 0) fun _ => rfl
    | succ n hk =>
      exact law.weaken (law.seq (ih _ _) (hk _ _)) fun ok => Bool.and_eq_true_iff.mpr ⟨ok,ok⟩
  | call _ ih => exact law.invoke (ih a s)

end Lorenz.Static
