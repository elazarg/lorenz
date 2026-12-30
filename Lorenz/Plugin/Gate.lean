import Lorenz.Plugin.Entry
import Lorenz.Plugin.Plan
import Lorenz.Plugin.Price
import Lorenz.Plugin.RateExpr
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

/-- Two linear terms saturating at adjacent integers have no input
between their caps. One comparison covers both, including the extra
counter test at the end of a short scan. -/
private def sumPrice (a b : Loan.Bound) (x y : Expr) : Expr :=
  match a, b with
  | .mul (.lit u) (.capped k), .mul (.lit v) (.capped m) =>
    if max k m ≤ min k m + 1 then
      Price.threshold (max k m)
        (.bin .mul (.const (BitVec.ofNat 32 (u+v))) (.get 0))
        (.const (BitVec.ofNat 32 (u*k+v*m)))
    else .bin .add x y
  | _, _ => .bin .add x y

private theorem sumPrice_ok {a b : Loan.Bound} {x y : Expr} {w : Env}
    (left : Price.Computes w x (a.eval (w 0).toNat))
    (right : Price.Computes w y (b.eval (w 0).toNat)) :
    Price.Computes w (sumPrice a b x y) (a.eval (w 0).toNat + b.eval (w 0).toNat) := by
  unfold sumPrice
  split
  · rename_i u k v m
    split
    · have input : Price.Computes w (.get 0) (w 0).toNat := ⟨_,rfl,fun _ => rfl⟩
      have h := Price.threshold_ok (max k m) (Price.mul (Price.literal (u+v)) input)
        (Price.literal (u*k+v*m))
      simp only [Loan.Bound.eval]
      split at h
      · rw [Nat.min_eq_left (show (w 0).toNat ≤ k by omega),
          Nat.min_eq_left (show (w 0).toNat ≤ m by omega), ← Nat.add_mul]
        exact h
      · rw [Nat.min_eq_right (show k ≤ (w 0).toNat by omega),
          Nat.min_eq_right (show m ≤ (w 0).toNat by omega)]
        exact h
    exact Price.add left right
  exact Price.add left right

private def lowerPrice : Loan.Bound → Expr
  | .lit n => .const (BitVec.ofNat 32 n)
  | .size => .get 0
  | .depth => bitLength
  | .rows d => Price.rowsAt 0 d
  | .capped k => Price.threshold k (.get 0) (.const (BitVec.ofNat 32 k))
  | .add a b => sumPrice a b (lowerPrice a) (lowerPrice b)
  | .mul a b => .bin .mul (lowerPrice a) (lowerPrice b)
  | .join a b => choose a b (lowerPrice a) (lowerPrice b)

private theorem lowerPrice_ok (b : Loan.Bound) (w : Env) :
    Price.Computes w (lowerPrice b) (b.eval (w 0).toNat) := by
  induction b with
  | lit n => exact Price.literal n
  | size => exact ⟨_,rfl,fun _ => rfl⟩
  | depth =>
    exact ⟨_,bitLength_eval w,fun h => by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]⟩
  | rows d => exact Price.rowsAt_ok 0 d
  | capped k =>
    have early : Price.Computes w (.get 0) (w 0).toNat := ⟨_,rfl,fun _ => rfl⟩
    have h := Price.threshold_ok k early (Price.literal k)
    rw [show (if (w 0).toNat < k then (w 0).toNat else k) = min (w 0).toNat k by split <;> omega] at h
    exact h
  | add a b ha hb => exact sumPrice_ok ha hb
  | mul a b ha hb => exact Price.mul ha hb
  | join a b ha hb => exact choose_ok ha hb

/-- Check the expanded size before letting the encoder traverse a gate.
A nested maximum may refer to each argument more than once. -/
def price (b : Loan.Bound) : Option Expr :=
  let e := lowerPrice b
  if Kernel.fitsExpr 1 e then some e else none

theorem price_computes {b : Loan.Bound} {e : Expr}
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
-- longest length. In particular, tests inside `bits`, caps and maxima move too.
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

/-- A checked stream declaration can only refer to its own reader slots. -/
private theorem rateScoped {b work n bill} (detail : Option (Stream.RateQuote b work n bill))
    {q : Stream.Rates} (h : detail.map Stream.RateQuote.rates = some q) :
    Stream.Rates.scoped n q = true := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact r.inRange

/-- Uniform prices retain the original unary bytes and longest-reader
calculation. A detailed work price reads its own factors directly. -/
def workPrice (p : Plan) (e : Entry) : Option Expr :=
  match e.provider.stepRates with
  | none =>
    if p.readers ≤ 1 then price e.work
    else (price e.work).bind fun a => checkedGate p.locals (atLength p.top a)
  | some q => checkedGate p.locals (.bin .add (rateExpr q) (.const 4))

/-- Keep just one intermediate result while forming a sum of products.
An atomic output price can go last. A larger price goes first so the
length sum adds at most two more stack slots above its result. -/
private def addInputs (used output : Expr) : Expr :=
  match output with
  | .const _ | .get _ => .bin .add used output
  | _ => .bin .add output used

private theorem addInputs_ok {w : Env} {x y : Expr} {n m : Nat}
    (used : Price.Computes w x n) (output : Price.Computes w y m) :
    Price.Computes w (addInputs x y) (n+m) := by
  have flipped := Price.add output used
  rw [Nat.add_comm] at flipped
  cases y <;> first | exact Price.add used output | exact flipped

/-- Charge every initialized input word in addition to the output bill.
The sum uses one local per reader even if the bill omits that reader. -/
def roomPrice (p : Plan) (e : Entry) : Option Expr :=
  if p.readers > maxExprDepth then none else
  match e.provider.widthRates with
  | none =>
    if p.readers ≤ 1 then price e.room
    else (price e.provider.output.bill).bind fun a =>
      checkedGate p.locals (.bin .add (lengthSum (p.readers-1)) (atLength p.top a))
  | some q =>
    checkedGate p.locals (addInputs (lengthSum (p.readers-1)) (rateExpr q))

theorem workPrice_sound {p : Plan} {e : Entry} {a : Expr}
    (ok : workPrice p e = some a) (readers : p.readers = e.provider.readers.length)
    (w : Env) (top : (w p.top).toNat = span (p.lengths w)) :
    Price.Computes w a (e.provider.costAt (p.lengths w) + 4) := by
  unfold workPrice at ok
  split at ok
  · rename_i uniform
    rw [Stream.Func.costAt,uniform]
    change Price.Computes w a (e.provider.cost (span (p.lengths w)) + 4)
    rw [← Entry.work_eval,← top]
    split at ok
    · rename_i one
      rw [Plan.top,ite_eq_left one]
      exact price_computes ok w
    obtain ⟨x,hx,check⟩ := Option.bind_eq_some_iff.mp ok
    rw [← checkedGate_ok check]
    exact atLength_ok hx _ _
  · rename_i q detail
    rw [Stream.Func.costAt,detail,← checkedGate_ok ok]
    have valid := rateScoped e.provider.bySteps detail
    rw [← readers] at valid
    exact Price.add (rateExpr_ok p w valid) (Price.literal 4)

theorem roomPrice_sound {p : Plan} {e : Entry} {a : Expr}
    (ok : roomPrice p e = some a) (readers : p.readers = e.provider.readers.length)
    (w : Env) (top : (w p.top).toNat = span (p.lengths w)) :
    Price.Computes w a ((p.lengths w).sum + e.provider.widthAt (p.lengths w)) := by
  have positive : 0 < p.readers := readers.symm ▸ e.positive
  have sum := lengthSum_ok (p.readers-1) w
  rw [Nat.sub_add_cancel positive] at sum
  unfold roomPrice at ok
  split at ok
  · contradiction
  split at ok
  · rename_i uniform
    rw [Stream.Func.widthAt,uniform]
    change Price.Computes w a ((p.lengths w).sum + e.provider.width (span (p.lengths w)))
    rw [← top]
    split at ok
    · have one : p.readers = 1 := by omega
      simpa [Plan.top,Plan.lengths,one,List.range_succ,lenSlot] using price_computes ok w
    obtain ⟨x,hx,check⟩ := Option.bind_eq_some_iff.mp ok
    rw [← checkedGate_ok check]
    exact Price.add sum (atLength_ok hx _ _)
  · rename_i q detail
    rw [Stream.Func.widthAt,detail,← checkedGate_ok ok]
    have valid := rateScoped e.provider.byWidth detail
    rw [← readers] at valid
    exact addInputs_ok sum (rateExpr_ok p w valid)

end Lorenz.Plugin
