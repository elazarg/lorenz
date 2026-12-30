import Lorenz.Wasm.Prefix

/-!
# Executable instructions for a direct word plugin

All labels except a value-producing `if` take and return no values. A
branch in this subset carries only a depth. Loads, stores and publication
take byte addresses in the guest. Four aligned bytes form one i32 word.

The guest can call import zero at most once. A call exposes its precise
memory slice to the host and leaves a receipt in the execution state.
-/
namespace Lorenz.Wasm.Direct

inductive Op where
  | const (value : Word)
  | get (i : Nat)
  | set (i : Nat)
  | tee (i : Nat)
  | eqz
  | bin (op : Bin)
  | select
  | cond (result : Bool) (yes no : List Op)
  | ret
  | block (body : List Op)
  | loop (body : List Op)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | load (offset : Nat)
  | store (offset : Nat)
  | call (i : Nat)
  deriving Repr

mutual
private def eqOp (a b : Op) : Decidable (a = b) := by
  cases a <;> cases b <;> try (apply isFalse; intro h; contradiction)
  all_goals try exact .isTrue rfl
  all_goals try (rename_i x y; exact decidable_of_iff' (x = y) (by simp))
  · rename_i r x y s a b
    let _ := eqList x a
    let _ := eqList y b
    exact decidable_of_iff' (r = s ∧ x = a ∧ y = b) (by simp)
  all_goals
    rename_i x y
    let _ := eqList x y
    exact decidable_of_iff' (x = y) (by simp)

private def eqList : (a b : List Op) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | x::xs, y::ys =>
    let _ := eqOp x y
    let _ := eqList xs ys
    decidable_of_iff' (x = y ∧ xs = ys) (by simp)
  | [], _::_ | _::_, [] => .isFalse (by simp)
end

instance : DecidableEq Op := eqOp

structure State where
  env : Env
  mem : Nat → Word
  sent : Option (List Word) := none

inductive Flow where
  | next (state : State) (stack : Stack)
  | jump (state : State) (depth : Nat)
  | returned (status : Word) (sent : Option (List Word))

abbrev Trace := Option (Flow × Cost)
abbrev Host := List Word → Bool

mutual
def liftOp : Prefix.Op → Op
  | .const v => .const v
  | .get i => .get i
  | .set i => .set i
  | .eqz => .eqz
  | .bin op => .bin op
  | .select => .select
  | .cond result yes no => .cond result (lift yes) (lift no)
  | .ret => .ret

def lift : List Prefix.Op → List Op
  | [] => []
  | x::xs => liftOp x :: lift xs
end

/-- The effective address is a natural sum. It does not wrap like an i32 add. -/
def index (pages offset : Nat) (addr : Word) : Option Nat :=
  let first := addr.toNat + offset
  if first % 4 = 0 ∧ first + 4 ≤ pages * 65536 then some (first / 4) else none

def slice (mem : Nat → Word) (base count : Nat) : List Word :=
  (List.range count).map fun i => mem (base + i)

def Fits (pages : Nat) (address count : Word) : Prop :=
  address.toNat % 4 = 0 ∧ address.toNat / 4 + count.toNat ≤ pages * 16384

instance (pages : Nat) (address count : Word) : Decidable (Fits pages address count) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Lorenz.Wasm.Direct
