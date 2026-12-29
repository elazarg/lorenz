import Lorenz.Plugin.Entry
import Lorenz.Plugin.Plan
import Lorenz.Plugin.Price
import Lorenz.Plugin.Depth
import Lorenz.Loan.Crossing
import Lorenz.Wasm.Reify

/-!
# Pricing an invocation before reading its first word

Compile the same monotone formulas used by the source checker. A proof
of which arm wins replaces a maximum by a length test. A check at the
deployment limit suffices for exact arithmetic at every admitted length.
-/
namespace Lorenz.Plugin
open Wasm

private def choose (a b : Loan.Bound) (x y : Expr) : Expr :=
  match a.crossing b with
  | some cut => Price.threshold cut x y
  | none =>
    match b.crossing a with
    | some cut => Price.threshold cut y x
    | none => Price.larger x y

private theorem choose_ok {a b : Loan.Bound} {x y : Expr} {w : Env}
    (left : Price.Computes w x (a.eval (w 0).toNat))
    (right : Price.Computes w y (b.eval (w 0).toNat)) :
    Price.Computes w (choose a b x y) (max (a.eval (w 0).toNat) (b.eval (w 0).toNat)) := by
  unfold choose
  split
  · rename_i cut h
    rw [Loan.Bound.crossing_sound h]
    exact Price.threshold_ok cut left right
  split
  · rename_i cut h
    rw [Nat.max_comm, Loan.Bound.crossing_sound h]
    exact Price.threshold_ok cut right left
  exact Price.larger_ok left right

private def lowerPrice : Loan.Bound → Expr
  | .lit n => .const (BitVec.ofNat 32 n)
  | .size => .get 0
  | .depth => bitLength
  | .add a b => .bin .add (lowerPrice a) (lowerPrice b)
  | .mul a b => .bin .mul (lowerPrice a) (lowerPrice b)
  | .join a b => choose a b (lowerPrice a) (lowerPrice b)

private theorem lowerPrice_ok (b : Loan.Bound) (w : Env) :
    Price.Computes w (lowerPrice b) (b.eval (w 0).toNat) := by
  induction b with
  | lit n => exact Price.literal n
  | size => exact ⟨_,rfl,fun _ => rfl⟩
  | depth =>
    exact ⟨_,bitLength_eval w,fun h => by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]⟩
  | add a b ha hb => exact Price.add ha hb
  | mul a b ha hb => exact Price.mul ha hb
  | join a b ha hb => exact choose_ok ha hb

/-- Check the expanded size before letting the encoder traverse a gate.
A nested maximum may refer to each argument more than once. -/
def price (b : Loan.Bound) : Option Expr :=
  let e := lowerPrice b
  if Kernel.fitsExpr 1 e then some e else none

theorem price_sound {b : Loan.Bound} {e : Expr} {n m : Nat}
    (ok : price b = some e) (env : Env) (input : (env 0).toNat = n)
    (fits : b.eval m < 2^32) (le : n ≤ m) :
    ∃ w, e.eval env = some w ∧ w.toNat = b.eval n := by
  unfold price at ok
  dsimp only at ok
  split at ok
  · cases ok
    have h := lowerPrice_ok b env
    rw [input] at h
    obtain ⟨w,ev,exactVal⟩ := h
    exact ⟨w,ev,exactVal (Nat.lt_of_le_of_lt (b.mono le) fits)⟩
  contradiction

def Entry.work (e : Entry) : Loan.Bound := e.provider.work.bill.plus (.lit 4)
def Entry.room (e : Entry) : Loan.Bound := Loan.Bound.size.plus e.provider.output.bill

@[simp] theorem Entry.work_eval (e : Entry) (n : Nat) :
    e.work.eval n = e.provider.cost n + 4 := by
  simp [work, Stream.Func.cost, Loan.Bound.eval]

@[simp] theorem Entry.room_eval (e : Entry) (n : Nat) :
    e.room.eval n = n + e.provider.width n := by
  simp [room, Stream.Func.width, Loan.Bound.eval]

end Lorenz.Plugin
