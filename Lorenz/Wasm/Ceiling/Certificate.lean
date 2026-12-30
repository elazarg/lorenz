import Lorenz.Wasm.Ceiling.Check
import Lorenz.Wasm.Ceiling.Decode

/-!
# An instruction certificate for literal module bytes

Require ordinary Wasm validation in the host. The export is `run`,
the first argument is an unsigned i32 length bounded by `limit`, and
one invocation has at most `budget` instruction attempts.
-/
namespace Lorenz.Wasm.Ceiling

def Certified (bytes : ByteArray) (limit budget : Nat) : Prop :=
  ∃ p : Entry, (decode bytes).toOption = some p ∧ Covers p limit budget

theorem Certified.prefix {bytes : ByteArray} {limit budget : Nat}
    (ok : Certified bytes limit budget) {p : Entry}
    (read : (decode bytes).toOption = some p) (n : Word) (args : List Word)
    (size : n.toNat ≤ limit) (arity : args.length + 1 = p.arity)
    {k : Nat} (path : Prefix p.code (initial (n::args)) k) : k ≤ budget := by
  obtain ⟨q,parsed,all⟩ := ok
  rw [read] at parsed
  have same : p = q := Option.some.inj parsed
  subst q
  exact all n args size arity k path

end Lorenz.Wasm.Ceiling
