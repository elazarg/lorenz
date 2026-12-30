import Lorenz.Wasm.Ceiling.Check
import Lorenz.Wasm.Ceiling.Decode

/-!
# An instruction certificate for literal module bytes

Require ordinary Wasm validation in the host. The export is `run`.
Its unsigned i32 length is bounded by `limit`. A price can depend on
that public length. The constant case gives a deployment ceiling.
-/
namespace Lorenz.Wasm.Ceiling

def Priced (bytes : ByteArray) (limit : Nat) (price : Nat → Nat) : Prop :=
  ∃ p : Entry, (decode bytes).toOption = some p ∧ CoversBy p limit price

def Certified (bytes : ByteArray) (limit budget : Nat) : Prop :=
  Priced bytes limit (fun _ => budget)

variable {bytes : ByteArray} {limit budget : Nat} {price : Nat → Nat}

theorem Priced.prefix (ok : Priced bytes limit price) {p : Entry}
    (read : (decode bytes).toOption = some p) (n : Word) (args : List Word)
    (size : n.toNat ≤ limit) (arity : args.length + 1 = p.arity)
    {k : Nat} (path : Prefix p.code (initial (n::args)) k) : k ≤ price n.toNat := by
  obtain ⟨q,parsed,all⟩ := ok
  rw [read] at parsed
  have same : p = q := Option.some.inj parsed
  subst q
  exact all n args size arity k path

theorem Certified.prefix (ok : Certified bytes limit budget) {p : Entry}
    (read : (decode bytes).toOption = some p) (n : Word) (args : List Word)
    (size : n.toNat ≤ limit) (arity : args.length + 1 = p.arity)
    {k : Nat} (path : Prefix p.code (initial (n::args)) k) : k ≤ budget :=
  Priced.prefix ok read n args size arity path

/-- Changing the public schedule can recover a single maximum, round
up to a price class or support a smaller length limit. -/
theorem Priced.weaken (ok : Priced bytes limit price)
    {n : Nat} (smaller : n ≤ limit) {other : Nat → Nat}
    (le : ∀ i ≤ n, price i ≤ other i) : Priced bytes n other := by
  obtain ⟨p,read,h⟩ := ok
  refine ⟨p,read,?_⟩
  intro i args valid arity k path
  exact Nat.le_trans (h i args (Nat.le_trans valid smaller) arity k path) (le _ valid)

/-- Two independently proved prices for the same bytes on the same
domain can be compared at the actual length. -/
theorem Priced.min (a : Priced bytes limit price) {other : Nat → Nat}
    (b : Priced bytes limit other) :
    Priced bytes limit (fun n => min (price n) (other n)) := by
  obtain ⟨p,read,h⟩ := a
  refine ⟨p,read,?_⟩
  intro n args size arity k path
  exact Nat.le_min.mpr ⟨h n args size arity k path,b.prefix read n args size arity path⟩

end Lorenz.Wasm.Ceiling
