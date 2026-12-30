import Lorenz.Loan.Price
import Lorenz.Stream.ByReader
import Lorenz.Stream.Width
import Lorenz.Stream.ExitWidth
import Lorenz.Stream.ScanCost

/-!
# Public prices by reader

A bound using `len(a)`, `min(len(a),len(b))`, `bits(len(a))` or `rows(len(a),d)`
is resolved against the stream's own formal readers. A substitute may rename
them because the bound records positions. The uniform price sets every
reader length to `n`.
-/
namespace Lorenz.Stream.Budget
open Scalar Scalar.Parse

inductive Ceiling where
  | common (b : Loan.Bound)
  | readers (rates : Rates)

private structure Part where
  value : Loan.Bound
  named : Bool
  common : Bool
  expand : Polynomial.Expand (List Factor)

private def reader (readers : List String) : Parser Nat := do
  expect "("
  let k ← name
  let some i := readers.idxOf? k | throw s!"expected a reader in stream price, found '{k}'"
  expect ")"
  return i

private def atom (readers : List String) (t : String) : Parser Part := do
  if (t == "bits" || t == "rows") && (← get).take 2 == ["(","len"] then
    expect "("
    expect "len"
    let i ← reader readers
    if t == "rows" then
      expect ","
      let d ← Loan.Elab.rowSize
      expect ")"
      return ⟨.rows d,true,false,fun f => some (Rates.rows i d, f)⟩
    expect ")"
    return ⟨.depth,true,false,fun f => some (Rates.bits i, f)⟩
  if t == "len" then
    let i ← reader readers
    return ⟨.size,true,false,fun f => some (Rates.reader i, f)⟩
  if t == "min" && (← get).take 2 != ["(","n"] then
    expect "("
    expect "len"
    let i ← reader readers
    expect ","
    expect "len"
    let j ← reader readers
    expect ")"
    return ⟨.size,true,false,fun f => some (Rates.pair i j, f)⟩
  let term ← Loan.Elab.term t
  match term with
  | .lit k => return ⟨term,false,false,fun f => some (Rates.lit k, f)⟩
  | _ => return ⟨term,false,true,fun _ => none⟩

private def combine (multiply : Bool) (a b : Part) : Part :=
  let op := if multiply then Rates.times else Rates.plus
  let term := if multiply then Loan.Bound.mul else Loan.Bound.add
  ⟨term a.value b.value, a.named || b.named, a.common || b.common, fun f => do
    let (r, rest) ← Polynomial.combine op multiply a.expand b.expand f
    guard (Rates.size r ≤ 512)
    return (r,rest)⟩

def ceiling (readers : List String) : Parser Ceiling := do
  let p ← Loan.Elab.polynomial (atom readers) (combine false) (combine true) 32
  if p.named then
    if p.common then
      throw "use either reader lengths or the common terms n, bits(n), min(n,K), rows(n,D) within one price"
    let some (terms,_) := p.expand Polynomial.workLimit
      | throw "reader price exceeds polynomial comparison work limit"
    unless Loan.Compare.affordable (Rates.uniform terms) do
      throw "uniform reader price exceeds polynomial comparison work limit"
    return .readers terms
  unless Loan.Compare.affordable p.value do throw "step bound exceeds polynomial comparison work limit"
  return .common p.value

private structure Checked (b : Block) (work : Bool) (arity : Nat) (p : Rates) : Type where
  inRange : Rates.scoped arity p = true
  covers : ∀ len, b.priceAt work (Scan.allowance len) ≤ Rates.eval len p

private def estimate? (b : Block) (work : Bool) : Option {p // b.rates work = p} :=
  match h : b.rates? work with
  | none => none
  | some p => some ⟨p, Block.rates_eq h⟩

/-- Check all length vectors, including those with empty readers. -/
private def check (fn : String) (names : List String) (b : Block) (work : Bool) (p : Rates) :
    Except String (Checked b work names.length p) := do
  let metric := if work then "pass step" else "width"
  let some actual := estimate? b work
    | throw s!"cannot bound '{fn}' {metric} within the reader analysis work limit"
  if keys : Rates.scoped names.length p = true then
    let offer (zip : ZipPrice) (a : Rates) (eq : b.rates work zip = a) :
        Option (Checked b work names.length p) :=
      if fits : Rates.fits a p = true then
        some ⟨keys, fun len => by
          have priced := b.rates_ok work len zip
          rw [eq] at priced
          exact Nat.le_trans priced (Rates.fits_sound fits len)⟩
      else none
    if let some q := offer .shorter actual.val actual.property then return q
    -- Project at each original zip, before commutative products lose its order.
    if actual.val.any (fun t => t.1.any Factor.isZip) then
      if let some q := offer .first _ rfl then return q
      if let some q := offer .second _ rfl then return q
    throw s!"cannot prove '{fn}' {metric} estimate {Rates.render names actual.val} ≤ {Rates.render names p}"
  throw "reader index outside stream signature"

private def uniform {b work arity p} (q : Checked b work arity p) :
    Loan.Quote (b.bound work).bound where
  bill := Rates.uniform p
  valid n := by
    rw [Formula.bound_eval, Block.bound_priceAt, Rates.uniform_eval]
    exact q.covers _

/-- A candidate for automatic publication must fit the existing uniform
price on the diagonal. Reader prices are monotone in every argument, so
the same comparison holds on every ragged input, including empty arrays. -/
private structure Candidate (b : Block) (work : Bool) (arity : Nat) (base : Loan.Bound) where
  rates : Rates
  proof : Checked b work arity rates
  fits : (Rates.uniform rates).fits base = true

private def candidate? (b : Block) (work : Bool) (arity : Nat) (base : Loan.Bound) :
    Option (Candidate b work arity base) := do
  let ⟨raw,found⟩ ← estimate? b work
  guard (Rates.size raw ≤ 512)
  -- Emit products before constants. The left-to-right sum then
  -- needs no stack slot to hold a literal during the first product.
  let product := fun t : List Factor × Nat => !t.1.isEmpty
  let rates := raw.filter product ++ raw.filter (fun t => !product t)
  guard (Loan.Compare.affordable (Rates.uniform rates))
  if scope : Rates.scoped arity rates = true then
    if fits : (Rates.uniform rates).fits base = true then
      return ⟨rates,⟨scope, fun len => by
        have h := b.rates_ok work len .shorter
        rw [found] at h
        have same : Rates.eval len rates = Rates.eval len raw :=
          Polynomial.eval_perm _ (List.filter_append_perm ..)
        exact same.symm ▸ h⟩,fits⟩
  none

/-- The caller retains its original estimate whenever a proof is unavailable.
The work and width choices are independent. -/
structure Choice (b : Block) (work : Bool) (arity : Nat) {α : Type}
    (bill : α → Loan.Bound) (base : α) where
  selected : α
  detail : Option (RateQuote b work arity (bill selected))
  noIncrease : ∀ ns, amount (bill selected) (detail.map RateQuote.rates) ns ≤
    (bill base).eval (ns.foldr max 0)

private def Choice.keep {b work arity α} {bill : α → Loan.Bound} {base : α} :
    Choice b work arity bill base :=
  ⟨base,none,fun _ => Nat.le_refl _⟩

private theorem Candidate.le {b work arity base} (c : Candidate b work arity base)
    (ns : List Nat) :
    Rates.atLengths ns c.rates ≤ base.eval (ns.foldr max 0) :=
  Nat.le_trans (Rates.le_uniform c.rates ns (longest_le.mp (Nat.le_refl _)))
    (Loan.Bound.fits_sound c.fits _)

def readerWork {readers params body} (base : Work readers params body) :
    Choice body true readers.length Work.bill base :=
  match candidate? body true readers.length base.bill with
  | none => .keep
  | some c => ⟨Work.structural readers params body (uniform c.proof),
      some ⟨c.rates,c.proof.inRange,rfl,c.proof.covers⟩,c.le⟩

def steps (fn : String) (readers params : List String) (body : Block) (policy : StepPolicy Ceiling) :
    Except String ((q : Work readers params body) ×
      Option (RateQuote body true readers.length q.bill)) := do
  let raw := Work.structural readers params body
  let inferred := (ScanCost.bySize readers params body).getD raw
  match policy with
  | .infer => return ⟨inferred, none⟩
  | .check (.common b) | .publish (.common b) =>
    if ok : inferred.bill.fits b = true then
      if let .publish _ := policy then return ⟨inferred.publish b ok, none⟩
      return ⟨inferred, none⟩
    -- The two formulas are independent proofs. Retain any explicit
    -- ceiling already justified by the original structural rule.
    if ok : raw.bill.fits b = true then
      if let .publish _ := policy then return ⟨raw.publish b ok, none⟩
      return ⟨raw, none⟩
    throw s!"cannot prove '{fn}' pass step estimate {inferred.bill} ≤ {b}"
  | .check (.readers p) | .publish (.readers p) =>
    let proof ← check fn readers body true p
    if let .publish _ := policy then
      return ⟨Work.structural readers params body (uniform proof),
        some ⟨p,proof.inRange,rfl,proof.covers⟩⟩
    return ⟨inferred, none⟩

/-- A width estimate may have fewer scan multipliers than the original
structural price. It must still cover the original code at every length. -/
private structure Estimate (body : Block) where
  shape : Block
  reason : Option Width.Reason
  safe : ∀ len, body.protects len (shape.priceAt false (Scan.allowance len))

private def exits? (b : Block) : Option (Estimate b) := do
  guard (b.spend 512).isSome
  return ⟨b.widthShape, some .onExit, fun len rs h f k => (b.validWidthShape rs len h f k).2⟩

private def Estimate.offer {b : Block} (e : Estimate b) (readers params : List String)
    (q : Loan.Quote (e.shape.bound false).bound) : Width readers params b where
  witness := e.reason
  inferred := (e.shape.bound false).bound
  quote := q
  valid := by
    intro rs args n h
    have peak := e.safe (fun _ => n) rs (fun i => length_readAt rs i n h)
      (Frame.start readers params rs args) 0
    simpa only [Frame.start, Sink.empty, Nat.zero_add, Formula.bound_eval, Block.bound_priceAt]
      using peak

private def Estimate.structural (b : Block) : Estimate b :=
  ⟨b, none, fun len rs h f k => (b.validFor rs len h f k).2⟩

private def Estimate.detail {b n p} (e : Estimate b) (proof : Checked e.shape false n p) :
    RateQuote b false n (Rates.uniform p) :=
  ⟨p,proof.inRange,rfl,fun len rs h f k => Nat.le_trans
    (e.safe len rs h f k) (Nat.add_le_add_left (proof.covers len) _)⟩

private def byReader (fn : String) (readers params : List String) {b : Block} (e : Estimate b)
    (p : Rates) : Except String ((q : Width readers params b) ×
      Option (RateQuote b false readers.length q.bill)) := do
  let proof ← check fn readers e.shape false p
  return ⟨e.offer readers params (uniform proof),
    some (e.detail proof)⟩

private def Estimate.tryWidth {body readers params} (e : Estimate body)
    (base : Width readers params body) :
    Option (Choice body false readers.length Width.bill base) := do
  let c ← candidate? e.shape false readers.length base.bill
  return ⟨e.offer readers params (uniform c.proof),
    some (e.detail c.proof),c.le⟩

def readerWidth {readers params body} (base : Width readers params body) :
    Choice body false readers.length Width.bill base := Id.run do
  let plain := Estimate.structural body
  let original := plain.tryWidth base
  -- A scan whose only writes precede a break can drop one growth
  -- factor. The independent all-length check still includes size zero.
  if let some e := exits? body then
    if let some alt := e.tryWidth base then
      let some first := original | return alt
      if alt.selected.bill.growth < first.selected.bill.growth then return alt
  return original.getD .keep

def width (fn : String) (readers params : List String) (body : Block) (limit : Option Ceiling) :
    Except String ((q : Width readers params body) ×
      Option (RateQuote body false readers.length q.bill)) := do
  match limit with
  | none => return ⟨Width.infer readers params body, none⟩
  | some (.common w) =>
    if let some q := Width.publish? readers params body w then return ⟨q.val, none⟩
    if let some e := exits? body then
      let q := e.offer readers params (.exact _)
      if ok : q.bill.fits w = true then return ⟨q.publish w ok, none⟩
    throw s!"cannot prove '{fn}' width estimate {(body.bound false).bound} ≤ {w}"
  | some (.readers p) =>
    let plain := Estimate.structural body
    let original := byReader fn readers params plain p
    if let .ok q := original then return q
    if let some e := exits? body then
      if let .ok q := byReader fn readers params e p then return q
    original

end Lorenz.Stream.Budget
