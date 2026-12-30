import Lorenz.Wasm.Function

/-!
# Sharing intermediate prices

Each assignment initializes the next fresh local. Both pricing tests
read the same locals. A failed expression traps before either test.
The meter counts each expression on its actual path and one `local.set`.
-/
namespace Lorenz.Plugin
open Wasm

/-- Each price can have a prefix of assignments. A step refusal
skips the assignments reserved for the cell price. -/
structure Batches where
  early : List Expr := []
  late : List Expr := []
  deriving DecidableEq, Repr

def Batches.all (b : Batches) := b.early ++ b.late

namespace Saves

def run (env : Env) (slot : Nat) : List Expr → Option Env
  | [] => some env
  | e :: rest => do run (store env slot (← e.eval env)) (slot+1) rest

def cost : List Expr → Cost
  | [] => ⟨0,0,0⟩
  | e :: rest => e.cost.save (cost rest)

def spent (env : Env) (slot : Nat) : List Expr → Cost
  | [] => ⟨0,0,0⟩
  | e :: rest => (e.spent env).save
      (spent (store env slot ((e.eval env).getD 0)) (slot+1) rest)

theorem spent_le (env : Env) (slot : Nat) (xs : List Expr) :
    (spent env slot xs).Le (cost xs) := by
  induction xs generalizing env slot with
  | nil => exact .refl _
  | cons e _ ih => exact (e.spent_le env).save (ih _ _)

theorem earlier {w v slot saves} (ok : run w slot saves = some v) {i : Nat} (h : i < slot) :
    v i = w i := by
  induction saves generalizing w slot with
  | nil =>
    simp only [run,Option.some.injEq] at ok
    rw [ok]
  | cons e saves ih =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨u,_,rest⟩ := ok
    rw [ih rest (by omega)]
    exact ite_eq_right (Nat.ne_of_lt h)

/-- The wrapper reaches the calls only after a successful run. The
total projection also preserves the ABI on the unreachable trap path. -/
def values (w : Env) (slot : Nat) (saves : List Expr) : Env := (run w slot saves).getD w

theorem values_before (w : Env) (slot : Nat) (saves : List Expr) {i : Nat} (h : i < slot) :
    values w slot saves i = w i := by
  unfold values
  cases ok : run w slot saves with
  | none => rfl
  | some v => exact earlier ok h

theorem append (w : Env) (slot : Nat) (xs ys : List Expr) :
    run w slot (xs ++ ys) =
      (run w slot xs).bind (fun v => run v (slot + xs.length) ys) := by
  induction xs generalizing w slot with
  | nil => simp [run]
  | cons e xs ih =>
    cases h : e.eval w <;> simp [run,h,ih,show slot+1+xs.length = slot+(xs.length+1) by omega]

end Saves
end Lorenz.Plugin
