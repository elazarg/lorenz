import Lorenz.Plugin.Entry
import Lorenz.Plugin.Plan

/-!
# Pricing an invocation before reading its first word

Products and sums may use modular i32 arithmetic. For a nonnegative
polynomial, a check at the deployment limit suffices to recover the
exact natural result at every permitted length.
-/
namespace Lorenz.Plugin
open Wasm

def price : Loan.Bound → Option Expr
  | .lit n => some (.const (BitVec.ofNat 32 n))
  | .size => some (.get 0)
  | .add a b => return .bin .add (← price a) (← price b)
  | .mul a b => return .bin .mul (← price a) (← price b)
  | .join .. | .depth => none

private theorem price_eq {b : Loan.Bound} {e : Expr} (ok : price b = some e)
    (env : Env) (n : Nat) (input : env 0 = BitVec.ofNat 32 n) :
    e.eval env = some (BitVec.ofNat 32 (b.eval n)) := by
  induction b generalizing e with
  | lit => cases ok; rfl
  | size => cases ok; exact congrArg some input
  | add a b ha hb | mul a b ha hb =>
    simp only [price, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    simp [Expr.eval, ha hx, hb hy, Bin.apply, Loan.Bound.eval, BitVec.ofNat_add, BitVec.ofNat_mul]
  | join | depth => contradiction

theorem price_sound {b : Loan.Bound} {e : Expr} {n m : Nat}
    (ok : price b = some e) (env : Env) (input : env 0 = BitVec.ofNat 32 n)
    (fits : b.eval m < 2^32) (le : n ≤ m) :
    ∃ w, e.eval env = some w ∧ w.toNat = b.eval n :=
  ⟨_, price_eq ok env n input, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (b.mono le) fits)]⟩

def Entry.work (e : Entry) : Loan.Bound := e.provider.work.bill.plus (.lit 4)
def Entry.room (e : Entry) : Loan.Bound := Loan.Bound.size.plus e.provider.output.bill

@[simp] theorem Entry.work_eval (e : Entry) (n : Nat) :
    e.work.eval n = e.provider.cost n + 4 := by
  simp [work, Stream.Func.cost, Loan.Bound.eval]

@[simp] theorem Entry.room_eval (e : Entry) (n : Nat) :
    e.room.eval n = n + e.provider.width n := by
  simp [room, Stream.Func.width, Loan.Bound.eval]

end Lorenz.Plugin
