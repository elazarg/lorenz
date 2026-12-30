import Lorenz.Plugin.Pipeline.Extent
import Lorenz.Plugin.Gate

/-!
# Pricing every stage before the first pass

Each stage sees just its own reader lengths. After the first pass the
preceding width expression supplies reader zero. Every remaining length
comes from an external input in source order. A certified count word can
lower the width passed to the next stage. Charge the inputs once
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

/-- Parameters follow all external lengths. Each consumed parameter
block advances the base independently of the number of readers. -/
private def Words (w : Env) (base : Nat) (args : List Word) : Prop :=
  ∀ i < args.length, w (base + i) = args[i]?.getD 0

private theorem Words.drop {w base args} (h : Words w base args) (k : Nat) :
    Words w (base + k) (args.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [Nat.add_assoc,h _ (by omega),List.getElem?_drop]

/-- Both operands must be exact before comparing them as unsigned words.
The conditional duplicates the width in the encoded tree, so check its
expanded size before giving it to the next stage. -/
private def handoff (slots base : Nat) (e : Entry) (width : Expr) : Option Expr :=
  match e.wordIndex with
  | none => some width
  | some i =>
    let arg := Expr.get (base + i)
    checked slots (.branch (.bin .lt width arg) width arg)

private theorem handoff_ok {slots base w e args a b ns}
    (words : Words w base args) (count : e.provider.params.length ≤ args.length)
    (width : Price.Computes w a (e.provider.widthAt ns))
    (room : e.provider.widthAt ns < 2^32)
    (ok : handoff slots base e a = some b) :
    Price.Computes w b (e.handoffWidth ns args) := by
  unfold handoff at ok
  unfold Entry.handoffWidth
  cases key : e.wordIndex with
  | none =>
    rw [key] at ok
    cases ok
    exact width
  | some i =>
    rw [key] at ok
    rw [← checked_eq ok]
    have lt : i < args.length := by
      obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp key
      exact Nat.lt_of_lt_of_le (Stream.Width.ByWord.index x.property) count
    have arg : args[i]? = some (w (base + i)) := by
      rw [words _ lt,List.getElem?_eq_getElem lt]
      rfl
    obtain ⟨v,ev,ex⟩ := width
    simp only [Option.bind_some,arg,← ex room]
    by_cases small : v < w (base + i)
    · refine ⟨v,by simp [Expr.eval,ev,Bin.apply,truth,small],fun _ => ?_⟩
      exact (Nat.min_eq_left (Nat.le_of_lt (BitVec.lt_def.mp small))).symm
    · refine ⟨w (base + i),by simp [Expr.eval,ev,Bin.apply,truth,small],fun _ => ?_⟩
      exact (Nat.min_eq_right (Nat.le_of_not_lt (mt BitVec.lt_def.mpr small))).symm

/-- If both following passes preserve or increase their first reader's
width, their live pair covers this pair. Compare the original contracts
independently of the actual values of the inputs. -/
private def growsWidth (f : Stream.Func) : Bool :=
  match f.widthRates with
  | none => Loan.Bound.size.fits f.output.bill
  | some r => Stream.Rates.fits (Stream.Rates.reader 0) r

private theorem growsWidth_ok {f : Stream.Func} (ok : growsWidth f = true) (n : Nat) (ns : List Nat) :
    n ≤ f.widthAt (n :: ns) := by
  unfold growsWidth at ok
  unfold Stream.Func.widthAt Stream.amount
  cases h : f.widthRates <;> rw [h] at ok
  · exact Nat.le_trans (Nat.le_max_left n (ns.foldr max 0))
      (Loan.Bound.fits_sound (a := .size) (b := f.output.bill) ok _)
  · rename_i r
    have le := Stream.Rates.fits_sound (x := Stream.Rates.reader 0) (y := r) ok
      (fun i => (n :: ns)[i]?.getD 0)
    rw [Stream.Rates.eval_reader] at le
    exact le

/-- A count word can shrink an otherwise increasing width. In that
case keep the live pair and compare it at run time. -/
private def grows (e : Entry) := e.wordIndex.isNone && growsWidth e.provider

private theorem grows_ok {e : Entry} (ok : grows e = true) (w : Nat) (ns : List Nat) :
    w ≤ e.provider.widthAt (w :: ns) ∧ ∀ args, w ≤ e.handoffWidth (w :: ns) args := by
  obtain ⟨key,width⟩ := Bool.and_eq_true_iff.mp ok
  have le := growsWidth_ok width w ns
  refine ⟨le,fun args => ?_⟩
  simpa [Entry.handoffWidth,Option.isNone_iff_eq_none.mp key] using le

private theorem first_grows {c : Pipeline} (ok : grows c.first = true)
    (w : Nat) (ns : List Nat) (args : List Word) : w ≤ (c.amounts (w :: ns) args).2.first := by
  cases c with
  | last e => exact (grows_ok (e := e) ok w ns).1
  | more e t =>
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
    simp only [amounts,eq,List.take_succ_cons,Scratch.prepend]
    exact (grows_ok (e := e) ok w (ns.take k)).2 args

private theorem dominated {e : Entry} {t : Pipeline}
    (ok : (grows e && grows t.first) = true) (w : Nat) (ns : List Nat) (args : List Word) :
    w + ((more e t).amounts (w :: ns) args).2.first ≤ ((more e t).amounts (w :: ns) args).2.peak := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
  simp only [amounts,eq,List.take_succ_cons,List.drop_succ_cons,Scratch.prepend]
  exact Nat.le_trans (Nat.add_le_add ((grows_ok left w (ns.take k)).2 args)
    (first_grows (c := t) right _ (ns.drop k) _)) (Nat.le_max_left ..)

/-- The last pair covers the final width. Check retained pairs before
comparing them, so merging consecutive duplicates only visits bounded trees. -/
private def pairs (slots : Nat) (a b : Expr) (rest : List Expr) : Pipeline → Option (List Expr)
  | .last _ => do return [← checked slots (.bin .add a b)]
  | .more e t => do
    if grows e && grows t.first then return rest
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

private theorem pairs_ok (t : Pipeline) {w a b n terms slots pairs'} {ns : List Nat} {args : List Word}
    (p : Price.Computes w a n)
    (q : Price.Computes w b (t.amounts (n :: ns) args).2.first)
    (r : Peaks w terms (t.amounts (n :: ns) args).2.peak)
    (room : (Scratch.prepend n (t.amounts (n :: ns) args).2).peak < 2^32)
    (ok : pairs slots a b terms t = some pairs') :
    Peaks w pairs' (Scratch.prepend n (t.amounts (n :: ns) args).2).peak := by
  have fit : n + (t.amounts (n :: ns) args).2.first < 2^32 :=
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
      simpa only [Scratch.prepend,Nat.max_eq_right (dominated le n ns args)] using r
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
private def accumulate (slots : Nat) : Pipeline → List Expr → Nat → Option Fees
  | .last e, xs, _ => do
    let a ← stage slots xs e.provider
    return ⟨a.1,a.2,[a.2]⟩
  | .more e t, xs, base => do
    let cut := e.provider.readers.length
    let a ← stage slots (xs.take cut) e.provider
    let width ← handoff slots base e a.2
    let rest ← accumulate slots t (width :: xs.drop cut) (base + e.provider.params.length)
    let work ← checked slots (.bin .add a.1 rest.work)
    let terms ← pairs slots width rest.first rest.terms t
    return ⟨work,width,terms⟩

private theorem accumulate_ok (p : Plan) {w slots} (c : Pipeline) {xs vs base args fee}
    (inputs : Inputs w xs vs) (arity : vs.length = c.readers)
    (words : Words w base args) (count : args.length = c.params)
    (sized : c.Sized) (valid : span (vs.map BitVec.toNat) ≤ c.limit)
    (capacity : c.lanes.1 + c.lanes.2 < 2^32)
    (ok : accumulate slots c xs base = some fee) :
    Price.Computes w fee.work (c.amounts (vs.map BitVec.toNat) args).1 ∧
    Price.Computes w fee.first (c.amounts (vs.map BitVec.toNat) args).2.first ∧
    Peaks w fee.terms (c.amounts (vs.map BitVec.toNat) args).2.peak := by
  induction c generalizing xs vs base args fee with
  | last e =>
    simp only [accumulate,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨time,width⟩,pass,rfl⟩ := ok
    obtain ⟨work,space⟩ := stage_ok p inputs arity pass
    exact ⟨work,space,Peaks.single (Nat.lt_of_le_of_lt
      ((last e).amounts_le args sized valid).2.2 capacity) space⟩
  | more e t ih =>
    simp only [accumulate,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨time,raw⟩,pass,width,cap,later,rest,_,ht,_,hp,rfl⟩ := ok
    rw [← checked_eq ht]
    let cut := e.provider.readers.length
    have readersEq : (vs.take cut).length = e.provider.readers.length := by
      rw [List.length_take,arity,readers,Nat.min_eq_left (Nat.le_add_right ..)]
    obtain ⟨work,ceiling⟩ := stage_ok p (inputs.take cut) readersEq pass
    rw [List.map_take] at work ceiling
    have room := Nat.lt_of_le_of_lt ((more e t).amounts_le args sized valid).2.2 capacity
    have raw_le := e.provider.widthAt_le _ (span_le.mp (prefix_le (.more e t) valid))
    have raw_fits : e.provider.width e.limit < 2^32 := by simp only [lanes] at capacity; omega
    have enough : e.provider.params.length ≤ args.length := by rw [count,params]; omega
    have space := handoff_ok words enough ceiling (Nat.lt_of_le_of_lt raw_le raw_fits) cap
    simp only [amounts] at room ⊢
    let middle := e.handoffWidth ((vs.map BitVec.toNat).take cut) args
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
    have tail := ih next size (words.drop e.provider.params.length)
      (by rw [List.length_drop,count,params]; omega) sized.2
      (by rw [sizes]; exact next_le sized valid (Nat.le_trans (e.handoffWidth_le _ args) raw_le))
      (by simp only [lanes] at capacity; omega) rest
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
    let slots := c.arity
    let xs := (List.range c.readers).map fun i => Expr.get (lenSlot i)
    let a ← accumulate slots c xs (4 + c.readers)
    let steps ← checked slots (.bin .add a.work (.const (BitVec.ofNat 32 (2 * c.stages + 2))))
    let cells ← checked slots (attach (inputSum (c.readers-1)) (longest a.terms))
    return (steps,cells)

/-- Each width before narrowing fits in its physical lane. Both the
comparison and the charge for the next stage see exact operands. -/
theorem prices_ok {c : Pipeline} {x y : Expr} (ok : c.prices = some (x,y)) {p : Plan}
    (readers : p.readers = c.readers) (w : Env)
    {args : List Word} (count : args.length = c.params)
    (words : ∀ i < c.params, w (4 + c.readers + i) = args[i]?.getD 0)
    (sized : c.Sized) (valid : span (p.lengths w) ≤ c.limit)
    (room : c.footprint < 2^32) :
    Price.Computes w x (c.quote (p.lengths w) args).steps ∧
    Price.Computes w y (c.quote (p.lengths w) args).cells := by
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
  have enough : c.lanes.1 + c.lanes.2 < 2^32 := by
    unfold footprint second at room
    omega
  have both := accumulate_ok p c exactInputs (by simp [vs]) (args := args)
    (fun i hi => words i (count ▸ hi)) count sized (by rwa [sizes]) enough passes
  rw [sizes] at both
  exact ⟨Price.add both.1 (Price.literal _),attach_ok sum both.2.2.maximum⟩

end Lorenz.Plugin.Pipeline
