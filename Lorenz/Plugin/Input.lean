import Lorenz.Stream.Model
import Lorenz.Wasm.Function

/-! A plugin's inputs occupy disjoint, fixed-size regions.
The longest input bounds each scan. Every live input contributes to space. -/
namespace Lorenz.Plugin
open Wasm (Word)

def sizes (rs : Stream.Readers) : List Nat := rs.map List.length

@[simp] theorem sizes_length (rs : Stream.Readers) : (sizes rs).length = rs.length :=
  List.length_map _

def span (ns : List Nat) : Nat := ns.foldr max 0

theorem span_le {ns : List Nat} {n : Nat} : span ns ≤ n ↔ ∀ k ∈ ns, k ≤ n := by
  induction ns with
  | nil => simp [span]
  | cons x xs ih =>
    change max x (span xs) ≤ n ↔ _
    simp only [List.forall_mem_cons, ← ih]; omega

theorem span_mem {ns : List Nat} {k : Nat} (h : k ∈ ns) : k ≤ span ns :=
  span_le.mp (Nat.le_refl _) k h

theorem bounded (rs : Stream.Readers) : ∀ xs ∈ rs, xs.length ≤ span (sizes rs) :=
  fun _ h => span_mem (List.mem_map_of_mem h)

/-- Keep the first input and the four grant locals in their original positions. -/
def lenSlot : Nat → Nat
  | 0 => 0
  | i+1 => 5+i

def rawArguments (lens args : List Word) (steps cells frames calls : Word) : List Word :=
  [lens.headD 0,steps,cells,frames,calls] ++ (lens.tail ++ args)

def arguments (ns : List Nat) (args : List Word) (steps cells frames calls : Word) : List Word :=
  [BitVec.ofNat 32 (ns.headD 0),steps,cells,frames,calls] ++
    (ns.tail.map (BitVec.ofNat 32) ++ args)

theorem raw_arguments (ns : List Nat) (args : List Word) (steps cells frames calls : Word) :
    rawArguments (ns.map (BitVec.ofNat 32)) args steps cells frames calls =
      arguments ns args steps cells frames calls := by
  cases ns <;> rfl

end Lorenz.Plugin
