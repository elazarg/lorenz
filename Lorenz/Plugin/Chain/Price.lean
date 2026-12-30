import Lorenz.Plugin.Chain.Entry
import Lorenz.Plugin.Gate

/-!
# Pricing the two passes before opening their inputs

Each stage sees its own list of reader lengths. The second list starts
with the expression for the first pass's width. A uniform bill uses the
maximum of just its list, while a detailed bill names positions in it.
-/
namespace Lorenz.Plugin.Chain
open Wasm

private def Inputs (w : Env) (xs : List Expr) (vs : List Word) : Prop :=
  xs.map (fun e => e.eval w) = vs.map some

private theorem Inputs.take {w xs vs} (h : Inputs w xs vs) (i : Nat) :
    Inputs w (xs.take i) (vs.take i) := by
  simpa only [Inputs,List.map_take] using congrArg (List.take i) h

private theorem Inputs.drop {w xs vs} (h : Inputs w xs vs) (i : Nat) :
    Inputs w (xs.drop i) (vs.drop i) := by
  simpa only [Inputs,List.map_drop] using congrArg (List.drop i) h

private theorem span_append (xs ys : List Nat) :
    span (xs ++ ys) = max (span xs) (span ys) := by
  induction xs with
  | nil => simp [span]
  | cons x xs ih =>
    change max x (span (xs ++ ys)) = max (max x (span xs)) (span ys)
    rw [ih,Nat.max_assoc]

/-- The two arms of a maximum occur in its test as well. Bisecting the
inputs bounds the expanded tree quadratically in the number of readers. -/
private def longest (xs : List Expr) : Expr :=
  if xs.length ≤ 1 then xs.headD (.const 0)
  else
    let k := xs.length / 2
    Price.larger (longest (xs.take k)) (longest (xs.drop k))
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

private theorem longest_ok {w xs vs} (h : Inputs w xs vs) :
    Price.Computes w (longest xs) (span (vs.map BitVec.toNat)) := by
  rw [longest]
  split
  · rename_i small
    cases xs with
    | nil =>
      have empty : vs = [] := by simpa [Inputs] using h.symm
      subst vs
      exact Price.literal 0
    | cons e es =>
      have empty : es = [] := by simpa using small
      subst es
      cases vs with
      | nil => simp [Inputs] at h
      | cons v vs =>
        simp [Inputs] at h
        obtain ⟨ev,rfl⟩ := h
        simpa [span] using (show Price.Computes w e v.toNat from ⟨v,ev,fun _ => rfl⟩)
  · have bound := Price.larger_ok (longest_ok (h.take (xs.length / 2)))
      (longest_ok (h.drop (xs.length / 2)))
    rw [← span_append,← List.map_append,List.take_append_drop] at bound
    exact bound
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

private def plug (arg : Nat → Expr) : Expr → Expr
  | .const x => .const x
  | .get i => arg i
  | .eqz a => .eqz (plug arg a)
  | .bin op x y => .bin op (plug arg x) (plug arg y)
  | .select x y t => .select (plug arg x) (plug arg y) (plug arg t)
  | .branch t x y => .branch (plug arg t) (plug arg x) (plug arg y)

private theorem plug_ok {w env : Env} {arg : Nat → Expr} {e : Expr} {n : Nat}
    (ok : ∀ i, (arg i).eval w = some (env i)) (h : Price.Computes env e n) :
    Price.Computes w (plug arg e) n := by
  have eq : ∀ a, (plug arg a).eval w = a.eval env := by
    intro a
    induction a <;> simp_all [plug,Expr.eval]
  simpa only [Price.Computes,eq] using h

private theorem uniform_ok {w xs vs b e} (h : Inputs w xs vs) (ok : price b = some e) :
    Price.Computes w (plug (fun _ => longest xs) e) (b.eval (span (vs.map BitVec.toNat))) := by
  have fits : span (vs.map BitVec.toNat) < 2^32 := by
    refine Nat.lt_of_le_of_lt (span_le.mpr ?_) (by decide : 2^32 - 1 < 2^32)
    intro n hn
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hn
    exact Nat.le_pred_of_lt v.isLt
  obtain ⟨v,ev,value⟩ := longest_ok h
  rw [← value fits]
  exact plug_ok (fun _ => ev) (price_computes ok (fun _ => v))

-- lenSlot 0 = 0 and lenSlot (i+1) = 5+i, so subtracting four recovers
-- the reader index at every local that a rate expression can read.
private def lookup (xs : List Expr) (i : Nat) : Expr :=
  xs[i-4]?.getD (.const 0)

private def values (vs : List Word) (i : Nat) : Word := vs[i-4]?.getD 0

private theorem lookup_ok {w xs vs} (h : Inputs w xs vs) (i : Nat) :
    (lookup xs i).eval w = some (values vs i) := by
  have eq := congrArg (fun ys => ys[i-4]?) h
  simp only [List.getElem?_map] at eq
  cases a : xs[i-4]? <;> cases b : vs[i-4]? <;>
    simp [a,b,lookup,values,Expr.eval] at eq ⊢
  exact eq

private theorem values_ok (p : Plan) (vs : List Word) :
    ({p with readers := vs.length} : Plan).lengths (values vs) = vs.map BitVec.toNat := by
  apply List.ext_getElem
  · simp [Plan.lengths]
  intro i _ hi
  have valid : i < vs.length := by simpa using hi
  have slot : lenSlot i - 4 = i := by cases i <;> simp [lenSlot] <;> omega
  simp [Plan.lengths,values,slot,List.getElem?_eq_getElem valid]

private def checked (slots : Nat) (x : Expr) : Option Expr :=
  if Kernel.fitsExpr slots x then some x else none

private theorem checked_eq {slots x y} (h : checked slots x = some y) : x = y := by
  unfold checked at h
  split at h
  · exact Option.some.inj h
  contradiction

/-- Check the template before traversing it. A uniform template has
already passed this check inside `price`. Check the expanded expression
again after substituting the actual inputs. -/
private def amount (slots : Nat) (xs : List Expr) (bill : Loan.Bound) :
    Option Stream.Rates → Option Expr
  | none => do
    let base ← price bill
    let peak := longest xs
    checked slots (plug (fun _ => peak) base)
  | some q => do
    let base ← checked (4 + xs.length) (rateExpr q)
    checked slots (plug (lookup xs) base)

private theorem amount_ok (p : Plan) {w xs vs slots e body work n bill}
    (detail : Option (Stream.RateQuote body work n bill))
    (inputs : Inputs w xs vs) (arity : vs.length = n)
    (ok : amount slots xs bill (detail.map Stream.RateQuote.rates) = some e) :
    Price.Computes w e (Stream.amount bill (detail.map Stream.RateQuote.rates)
      (vs.map BitVec.toNat)) := by
  cases detail with
  | none =>
    simp only [Option.map_none,amount,bind] at ok
    obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp ok
    rw [← checked_eq check]
    exact uniform_ok inputs ha
  | some q =>
    simp only [Option.map_some,amount,bind] at ok
    obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp ok
    rw [← checked_eq check,← checked_eq ha]
    have valid : Stream.Rates.scoped vs.length q.rates = true := arity.symm ▸ q.inRange
    have sound := rateExpr_ok {p with readers := vs.length} (values vs) valid
    rw [values_ok] at sound
    exact plug_ok (lookup_ok inputs) sound

private def stage (slots : Nat) (xs : List Expr) (f : Stream.Func) : Option (Expr × Expr) := do
  let steps ← amount slots xs f.work.bill f.stepRates
  let width ← amount slots xs f.output.bill f.widthRates
  return (steps,width)

private theorem stage_ok (p : Plan) {slots xs vs w f steps width}
    (inputs : Inputs w xs vs) (arity : vs.length = f.readers.length)
    (ok : stage slots xs f = some (steps,width)) :
    Price.Computes w steps (f.costAt (vs.map BitVec.toNat)) ∧
    Price.Computes w width (f.widthAt (vs.map BitVec.toNat)) := by
  simp only [stage,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨a,ha,b,hb,rfl,rfl⟩ := ok
  exact ⟨amount_ok p f.bySteps inputs arity ha,amount_ok p f.byWidth inputs arity hb⟩

private def inputSum : Nat → Expr
  | 0 => .get 0
  | i+1 => .bin .add (inputSum i) (.get (lenSlot (i+1)))

private theorem inputSum_ok (i : Nat) (w : Env) :
    Price.Computes w (inputSum i)
      (((List.range (i+1)).map fun j => (w (lenSlot j)).toNat).sum) := by
  induction i with
  | zero =>
    simp only [List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    exact ⟨_,rfl,fun _ => rfl⟩
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Price.add ih ⟨_,rfl,fun _ => rfl⟩

/-- First evaluate stage-local prices. The middle expression supplies
reader zero of the consumer, and each later reader uses its own external
local. Fold the two fixed stage charges (2 and 4) into one addition.
Check both final gates too, since adding a parent increases the depth. -/
def prices (c : Chain) : Option (Expr × Expr) :=
  if c.readers > maxExprDepth then none else do
    let slots := 4 + c.readers
    let xs := (List.range c.readers).map fun i => Expr.get (lenSlot i)
    let a ← stage slots (xs.take c.cut) c.first.provider
    let b ← stage slots (a.2 :: xs.drop c.cut) c.last.provider
    let steps ← checked slots (.bin .add (.bin .add a.1 b.1) (.const 6))
    let cells ← checked slots (.bin .add (.bin .add (inputSum (c.readers-1)) a.2) b.2)
    return (steps,cells)

/-- Replacing a reader by the producer's price needs its exact value.
The input limit ensures this premise before either price is tested. -/
theorem prices_ok {c : Chain} {x y : Expr} (ok : c.prices = some (x,y)) {p : Plan}
    (readers : p.readers = c.readers) (w : Env)
    (middle : c.first.provider.widthAt ((p.lengths w).take c.cut) < 2^32) :
    Price.Computes w x (c.quote (p.lengths w)).steps ∧
    Price.Computes w y (c.quote (p.lengths w)).cells := by
  unfold prices at ok
  split at ok
  · contradiction
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨u,mid⟩,left,⟨v,last⟩,right,_,hx,_,hy,rfl,rfl⟩ := ok
  rw [← checked_eq hx,← checked_eq hy]

  let xs := (List.range c.readers).map fun i => Expr.get (lenSlot i)
  let vs := (List.range c.readers).map fun i => w (lenSlot i)
  have exactInputs : Inputs w xs vs := by simp [Inputs,xs,vs,Expr.eval,Function.comp_def]
  have sizes : vs.map BitVec.toNat = p.lengths w := by
    simp [vs,Plan.lengths,readers,Function.comp_def]
  have arity : (vs.take c.cut).length = c.first.provider.readers.length := by
    simp [vs,Chain.readers,cut]
  obtain ⟨firstWork,firstWidth⟩ := stage_ok p (exactInputs.take c.cut) arity left
  rw [List.map_take,sizes] at firstWork firstWidth
  obtain ⟨value,ev,exactValue⟩ := firstWidth

  have next : Inputs w (mid :: xs.drop c.cut) (value :: vs.drop c.cut) := by
    simp only [Inputs,List.map_cons,ev]
    exact congrArg (some value :: ·) (exactInputs.drop c.cut)
  have count : (value :: vs.drop c.cut).length = c.last.provider.readers.length := by
    have := c.last.positive
    simp only [List.length_cons,List.length_drop,vs,List.length_map,List.length_range,Chain.readers]
    omega
  obtain ⟨lastWork,lastWidth⟩ := stage_ok p next count right
  rw [List.map_cons,List.map_drop,sizes,exactValue middle] at lastWork lastWidth

  have positive : 0 < c.readers := Nat.lt_of_lt_of_le c.first.positive (Nat.le_add_right ..)
  have total := inputSum_ok (c.readers-1) w
  rw [Nat.sub_add_cancel positive] at total
  have work := Price.add (Price.add firstWork lastWork) (Price.literal 6)
  have fees (a b : Nat) : a+b+6 = a+2+(b+4) := by omega
  rw [fees] at work
  have sum : Price.Computes w (inputSum (c.readers-1)) (p.lengths w).sum := by
    rw [Plan.lengths,readers]
    exact total
  exact ⟨work,Price.add (Price.add sum ⟨value,ev,exactValue⟩) lastWidth⟩

end Lorenz.Plugin.Chain
