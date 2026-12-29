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

private theorem price_computes {b : Loan.Bound} {e : Expr}
    (ok : price b = some e) (env : Env) :
    Price.Computes env e (b.eval (env 0).toNat) := by
  unfold price at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact lowerPrice_ok b env
  contradiction

theorem price_sound {b : Loan.Bound} {e : Expr} {n m : Nat}
    (ok : price b = some e) (env : Env) (input : (env 0).toNat = n)
    (fits : b.eval m < 2^32) (le : n ≤ m) :
    ∃ w, e.eval env = some w ∧ w.toNat = b.eval n := by
  have h := price_computes ok env
  rw [input] at h
  obtain ⟨w,ev,exactVal⟩ := h
  exact ⟨w,ev,exactVal (Nat.lt_of_le_of_lt (b.mono le) fits)⟩

def Entry.work (e : Entry) : Loan.Bound := e.provider.work.bill.plus (.lit 4)
def Entry.room (e : Entry) : Loan.Bound := Loan.Bound.size.plus e.provider.output.bill

@[simp] theorem Entry.work_eval (e : Entry) (n : Nat) :
    e.work.eval n = e.provider.cost n + 4 := by
  simp [work, Stream.Func.cost, Loan.Bound.eval]

@[simp] theorem Entry.room_eval (e : Entry) (n : Nat) :
    e.room.eval n = n + e.provider.width n := by
  simp [room, Stream.Func.width, Loan.Bound.eval]

-- Transport a checked unary expression to the local containing the
-- longest length. In particular, tests inside `bits` and maxima move too.
private def atLength (i : Nat) : Expr → Expr
  | .const n => .const n
  | .get j => .get (if j = 0 then i else j)
  | .eqz x => .eqz (atLength i x)
  | .bin op x y => .bin op (atLength i x) (atLength i y)
  | .select x y c => .select (atLength i x) (atLength i y) (atLength i c)
  | .branch c x y => .branch (atLength i c) (atLength i x) (atLength i y)

private theorem atLength_eval (i : Nat) (a : Expr) (w : Env) :
    (atLength i a).eval w = a.eval (store w 0 (w i)) := by
  induction a <;> simp_all [atLength,Expr.eval,store]
  split <;> rfl

private theorem atLength_ok {b : Loan.Bound} {a : Expr} (ok : price b = some a)
    (i : Nat) (w : Env) : Price.Computes w (atLength i a) (b.eval (w i).toNat) := by
  have h := price_computes ok (store w 0 (w i))
  unfold Price.Computes at h ⊢
  rw [atLength_eval]
  simpa [store] using h

-- A left-associated sum of n+1 lengths needs at most two stack positions.
private def lengthSum : Nat → Expr
  | 0 => .get 0
  | i+1 => .bin .add (lengthSum i) (.get (lenSlot (i+1)))

private theorem lengthSum_ok (n : Nat) (w : Env) :
    Price.Computes w (lengthSum n)
      (((List.range (n+1)).map fun i => (w (lenSlot i)).toNat).sum) := by
  induction n with
  | zero =>
    simp only [List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    exact ⟨_,rfl,fun _ => rfl⟩
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Price.add ih ⟨_,rfl,fun _ => rfl⟩

private def checkedGate (slots : Nat) (a : Expr) : Option Expr :=
  if Kernel.fitsExpr slots a then some a else none

private theorem checkedGate_ok {slots : Nat} {a x : Expr} (ok : checkedGate slots a = some x) :
    a = x := by
  unfold checkedGate at ok
  split at ok
  · exact Option.some.inj ok
  contradiction

/-- For one reader keep the original bytes. Check the unary expansion
before traversing it, then check the final expression against the layout. -/
def workPrice (p : Plan) (e : Entry) : Option Expr :=
  if p.readers ≤ 1 then price e.work
  else (price e.work).bind fun a => checkedGate p.locals (atLength p.top a)

/-- Account for each live input and the output bound at the maximum
length. Cap the number of additions before constructing the sum. -/
def roomPrice (p : Plan) (e : Entry) : Option Expr :=
  if p.readers ≤ 1 then price e.room
  else if p.readers > maxExprDepth then none
  else (price e.provider.output.bill).bind fun a =>
    checkedGate p.locals (.bin .add (lengthSum (p.readers-1)) (atLength p.top a))

theorem workPrice_sound {p : Plan} {e : Entry} {a : Expr}
    (ok : workPrice p e = some a) (w : Env) :
    Price.Computes w a (e.work.eval (w p.top).toNat) := by
  unfold workPrice at ok
  split at ok
  · rename_i one
    rw [Plan.top,ite_eq_left one]
    exact price_computes ok w
  obtain ⟨x,hx,check⟩ := Option.bind_eq_some_iff.mp ok
  rw [← checkedGate_ok check]
  exact atLength_ok hx _ _

theorem roomPrice_sound {p : Plan} {e : Entry} {a : Expr}
    (ok : roomPrice p e = some a) (positive : 0 < p.readers) (w : Env) :
    Price.Computes w a ((p.lengths w).sum + e.provider.width (w p.top).toNat) := by
  unfold roomPrice at ok
  split at ok
  · have one : p.readers = 1 := by omega
    simpa [Plan.top,Plan.lengths,one,List.range_succ,lenSlot] using price_computes ok w
  split at ok
  · contradiction
  obtain ⟨x,hx,check⟩ := Option.bind_eq_some_iff.mp ok
  rw [← checkedGate_ok check]
  have sum := lengthSum_ok (p.readers-1) w
  rw [Nat.sub_add_cancel positive] at sum
  exact Price.add sum (atLength_ok hx _ _)

end Lorenz.Plugin
