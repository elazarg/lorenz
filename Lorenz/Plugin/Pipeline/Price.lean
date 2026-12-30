import Lorenz.Plugin.Pipeline.Entry
import Lorenz.Plugin.Gate

/-!
# Pricing every stage before the first pass

Each stage sees just its own reader lengths. After the first pass the
preceding width expression supplies reader zero. Every remaining length
comes from an external input in source order. Charge the inputs once
and reserve the largest simultaneous pair of scratch buffers.
-/
namespace Lorenz.Plugin.Pipeline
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

/-- If both following passes preserve or increase their first reader's
width, their live pair covers this pair. Compare the original contracts
independently of the actual values of the inputs. -/
private def grows (f : Stream.Func) : Bool :=
  match f.widthRates with
  | none => Loan.Bound.size.fits f.output.bill
  | some r => Stream.Rates.fits (Stream.Rates.reader 0) r

private theorem grows_ok {f : Stream.Func} (ok : grows f = true) (n : Nat) (ns : List Nat) :
    n ≤ f.widthAt (n :: ns) := by
  unfold grows at ok
  unfold Stream.Func.widthAt Stream.amount
  cases h : f.widthRates <;> rw [h] at ok
  · exact Nat.le_trans (Nat.le_max_left n (ns.foldr max 0))
      (Loan.Bound.fits_sound (a := .size) (b := f.output.bill) ok _)
  · rename_i r
    have le := Stream.Rates.fits_sound (x := Stream.Rates.reader 0) (y := r) ok
      (fun i => (n :: ns)[i]?.getD 0)
    rw [Stream.Rates.eval_reader] at le
    exact le

private theorem first_grows {c : Pipeline} (ok : grows c.first.provider = true)
    (w : Nat) (ns : List Nat) : w ≤ (c.amounts (w :: ns)).2.first := by
  cases c with
  | last e => exact grows_ok (f := e.provider) ok w ns
  | more e t =>
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
    simp only [amounts,eq,List.take_succ_cons,Scratch.prepend]
    exact grows_ok (f := e.provider) ok w (ns.take k)

private theorem dominated {e : Entry} {t : Pipeline}
    (ok : (grows e.provider && grows t.first.provider) = true) (w : Nat) (ns : List Nat) :
    w + ((more e t).amounts (w :: ns)).2.first ≤ ((more e t).amounts (w :: ns)).2.peak := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
  simp only [amounts,eq,List.take_succ_cons,List.drop_succ_cons,Scratch.prepend]
  exact Nat.le_trans (Nat.add_le_add (grows_ok left w (ns.take k))
    (first_grows (c := t) right _ (ns.drop k))) (Nat.le_max_left ..)

/-- The last pair covers the final width. Check retained pairs before
comparing them, so merging consecutive duplicates only visits bounded trees. -/
private def pairs (slots : Nat) (a b : Expr) (rest : List Expr) : Pipeline → Option (List Expr)
  | .last _ => do return [← checked slots (.bin .add a b)]
  | .more e t => do
    if grows e.provider && grows t.first.provider then return rest
    let pair ← checked slots (.bin .add a b)
    return if rest.head? = some pair then rest else pair :: rest

private def Peaks (w : Env) (terms : List Expr) (n : Nat) : Prop :=
  ∃ vs, Inputs w terms vs ∧ span (vs.map BitVec.toNat) = n

private theorem Peaks.single {w e n} (room : n < 2^32) (p : Price.Computes w e n) :
    Peaks w [e] n := by
  obtain ⟨v,ev,ex⟩ := p
  exact ⟨[v],by simp [Inputs,ev],by simp [span,ex room]⟩

private theorem Peaks.cons {w e n terms m} (room : n < 2^32) (p : Price.Computes w e n)
    (tail : Peaks w terms m) :
    Peaks w (if terms.head? = some e then terms else e :: terms) (max n m) := by
  obtain ⟨vs,h,rfl⟩ := tail
  obtain ⟨v,ev,ex⟩ := p
  split
  · rename_i same
    have first := congrArg List.head? h
    cases vs <;> simp [same,ev] at first
    subst_vars
    exact ⟨_,h,by simp [span,ex room,← Nat.max_assoc]⟩
  · exact ⟨v :: vs,by simp [Inputs,ev] at h ⊢; exact h,
      by simp [span,ex room]⟩

private theorem Peaks.maximum {w terms n} (h : Peaks w terms n) :
    Price.Computes w (longest terms) n := by
  obtain ⟨vs,h,rfl⟩ := h
  exact longest_ok h

private theorem pairs_ok (t : Pipeline) {w a b n terms slots pairs'} {ns : List Nat}
    (p : Price.Computes w a n)
    (q : Price.Computes w b (t.amounts (n :: ns)).2.first)
    (r : Peaks w terms (t.amounts (n :: ns)).2.peak)
    (room : (Scratch.prepend n (t.amounts (n :: ns)).2).peak < 2^32)
    (ok : pairs slots a b terms t = some pairs') :
    Peaks w pairs' (Scratch.prepend n (t.amounts (n :: ns)).2).peak := by
  have fit : n + (t.amounts (n :: ns)).2.first < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_max_left ..) room
  cases t with
  | last e =>
    simp only [pairs,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,hp,rfl⟩ := ok
    rw [← checked_eq hp]
    simp only [amounts,Scratch.two]
    exact Peaks.single fit (Price.add p q)
  | more e t =>
    rw [pairs] at ok
    split at ok
    · rename_i le
      cases ok
      simpa only [Scratch.prepend,Nat.max_eq_right (dominated le n ns)] using r
    · simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,hp,rfl⟩ := ok
      rw [← checked_eq hp]
      exact Peaks.cons fit (Price.add p q) r

private structure Fees where
  work : Expr
  first : Expr
  terms : List Expr

/-- Forward a checked width without traversing it during substitution.
Check the running work sum as it grows and delay the balanced maximum
until we have all the surviving pairs. -/
private def accumulate (slots : Nat) : Pipeline → List Expr → Option Fees
  | .last e, xs => do
    let a ← stage slots xs e.provider
    return ⟨a.1,a.2,[a.2]⟩
  | .more e t, xs => do
    let cut := e.provider.readers.length
    let a ← stage slots (xs.take cut) e.provider
    let rest ← accumulate slots t (a.2 :: xs.drop cut)
    let work ← checked slots (.bin .add a.1 rest.work)
    let terms ← pairs slots a.2 rest.first rest.terms t
    return ⟨work,a.2,terms⟩

private theorem accumulate_ok (p : Plan) {w slots} (c : Pipeline) {xs vs fee}
    (inputs : Inputs w xs vs) (arity : vs.length = c.readers)
    (room : (c.amounts (vs.map BitVec.toNat)).2.peak < 2^32)
    (ok : accumulate slots c xs = some fee) :
    Price.Computes w fee.work (c.amounts (vs.map BitVec.toNat)).1 ∧
    Price.Computes w fee.first (c.amounts (vs.map BitVec.toNat)).2.first ∧
    Peaks w fee.terms (c.amounts (vs.map BitVec.toNat)).2.peak := by
  induction c generalizing xs vs fee with
  | last e =>
    simp only [accumulate,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨time,width⟩,pass,rfl⟩ := ok
    obtain ⟨work,space⟩ := stage_ok p inputs arity pass
    exact ⟨work,space,Peaks.single room space⟩
  | more e t ih =>
    simp only [accumulate,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨time,width⟩,pass,later,rest,_,ht,_,hp,rfl⟩ := ok
    rw [← checked_eq ht]
    let cut := e.provider.readers.length
    have count : (vs.take cut).length = e.provider.readers.length := by
      rw [List.length_take,arity,readers,Nat.min_eq_left (Nat.le_add_right ..)]
    obtain ⟨work,space⟩ := stage_ok p (inputs.take cut) count pass
    rw [List.map_take] at work space
    simp only [amounts] at room ⊢
    let middle := e.provider.widthAt ((vs.map BitVec.toNat).take cut)
    have fits : middle < 2^32 := Nat.lt_of_le_of_lt (Scratch.prepend ..).fit room
    obtain ⟨value,ev,exactValue⟩ := space
    have next : Inputs w (width :: xs.drop cut) (value :: vs.drop cut) := by
      simp only [Inputs,List.map_cons,ev]
      exact congrArg (some value :: ·) (inputs.drop cut)
    have size : (value :: vs.drop cut).length = t.readers := by
      have pos := t.readers_pos
      simp only [List.length_cons,List.length_drop,arity,readers,cut]
      omega
    have sizes : (value :: vs.drop cut).map BitVec.toNat =
        middle :: (vs.map BitVec.toNat).drop cut := by
      rw [List.map_cons,List.map_drop,exactValue fits]
    have tail := ih next size
      (by rw [sizes]; exact Nat.lt_of_le_of_lt (Nat.le_max_right ..) room) rest
    rw [sizes] at tail
    have width_ok : Price.Computes w width middle := ⟨value,ev,exactValue⟩
    exact ⟨Price.add work tail.1,width_ok,pairs_ok t width_ok tail.2.1 tail.2.2 room hp⟩

/-- Keep the original left-associated sum when a single pair suffices. -/
private def attach (base : Expr) : Expr → Expr
  | .bin .add x y => .bin .add (.bin .add base x) y
  | x => .bin .add base x

private theorem attach_ok {w base peak n m}
    (a : Price.Computes w base n) (b : Price.Computes w peak m) :
    Price.Computes w (attach base peak) (n + m) := by
  have eq : (attach base peak).eval w = (Expr.bin .add base peak).eval w := by
    unfold attach
    split
    · rename_i x y
      cases e : base.eval w <;> cases f : x.eval w <;> cases g : y.eval w <;>
        simp [Expr.eval,e,f,g,Bin.apply,BitVec.add_assoc]
    · rfl
  simpa only [Price.Computes,eq] using Price.add a b

/-- Add external inputs once to the greatest live pair. Check the
expanded maximum before encoding, counting every shared occurrence. -/
def prices (c : Pipeline) : Option (Expr × Expr) :=
  if c.readers > maxExprDepth || c.stages > maxExprDepth then none else do
    let slots := 4 + c.readers
    let xs := (List.range c.readers).map fun i => Expr.get (lenSlot i)
    let a ← accumulate slots c xs
    let steps ← checked slots (.bin .add a.work (.const (BitVec.ofNat 32 (2 * c.stages + 2))))
    let cells ← checked slots (attach (inputSum (c.readers-1)) (longest a.terms))
    return (steps,cells)

/-- Every forwarded width is bounded by the live scratch peak. If
the reservation fits, every consumer sees the exact producer width. -/
theorem prices_ok {c : Pipeline} {x y : Expr} (ok : c.prices = some (x,y)) {p : Plan}
    (readers : p.readers = c.readers) (w : Env)
    (room : (c.quote (p.lengths w)).cells < 2^32) :
    Price.Computes w x (c.quote (p.lengths w)).steps ∧
    Price.Computes w y (c.quote (p.lengths w)).cells := by
  unfold prices at ok
  split at ok
  · contradiction
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨fee,passes,_,hx,_,hy,rfl,rfl⟩ := ok
  rw [← checked_eq hx,← checked_eq hy]
  let xs := (List.range c.readers).map fun i => Expr.get (lenSlot i)
  let vs := (List.range c.readers).map fun i => w (lenSlot i)
  have exactInputs : Inputs w xs vs := by simp [Inputs,xs,vs,Expr.eval,Function.comp_def]
  have sizes : vs.map BitVec.toNat = p.lengths w := by
    simp [vs,Plan.lengths,readers,Function.comp_def]
  have sum : Price.Computes w (inputSum (c.readers-1)) (p.lengths w).sum := by
    have total := inputSum_ok (c.readers-1) w
    rw [Nat.sub_add_cancel c.readers_pos] at total
    rw [Plan.lengths,readers]
    exact total
  have enough : (c.amounts (vs.map BitVec.toNat)).2.peak < 2^32 := by
    rw [sizes]
    exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) room
  have both := accumulate_ok p c exactInputs (by simp [vs]) enough passes
  rw [sizes] at both
  exact ⟨Price.add both.1 (Price.literal _),attach_ok sum both.2.2.maximum⟩

end Lorenz.Plugin.Pipeline
