import Lorenz.Modules

/-!
# Resource conformance between libraries

Every old export must retain its kind, name, parameter types and return shape.
An implementation may reduce a price, result upper bound or output width.
A read-only target can replace a mutable one. The reverse would expand the
provider's authority and invalidate facts about the caller's array.
A published exact word formula must hold for the replacement as well.
-/
namespace Lorenz.Modules

namespace Replacement

/-- Streams and loans take a primary array, then any readers, then words.
Function kind and write permission are checked separately. -/
structure Signature where
  name : String
  readers : Nat
  words : Nat
  returnsWord : Bool
  deriving DecidableEq

def signatureLoan (f : Loan.Func) : Signature :=
  ⟨f.name, f.readers.length, f.params.length, f.returnsWord⟩

def signatureStream (f : Stream.Func) : Signature :=
  ⟨f.name, f.readers.length, f.params.length, f.returnsWord⟩

def wordFits (a b : Scalar.Helper) : Bool :=
  decide (a.name = b.name ∧ a.params.length = b.params.length ∧ a.cost ≤ b.cost ∧ a.upper ≤ b.upper)
    && a.preserves b

def ExactResult (a b : Scalar.Helper) : Prop :=
  ∀ xs t, b.result = some t → (a.run xs).1 = t.eval (Scalar.values xs)

theorem wordFits_sound {a b : Scalar.Helper} (h : wordFits a b = true) :
    a.name = b.name ∧ a.params.length = b.params.length ∧ a.cost ≤ b.cost ∧
      a.upper ≤ b.upper ∧ ExactResult a b := by
  simp only [wordFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨name, args, cost, bound⟩, ok⟩ := h
  exact ⟨name, args, cost, bound, Scalar.Helper.preserves_sound ok⟩

theorem exact_word {a b : Scalar.Helper} (h : wordFits a b = true) (args : List Scalar.Word)
    (published : b.result.isSome) : (a.run args).1 = (b.run args).1 := by
  obtain ⟨t, yes⟩ := Option.isSome_iff_exists.mp published
  exact ((wordFits_sound h).2.2.2.2 args t yes).trans (b.correct args t yes).symm

theorem word_run {a b : Scalar.Helper} (h : wordFits a b = true) (args : List Scalar.Word) :
    (a.run args).2 ≤ b.cost ∧ (a.run args).1.toNat ≤ b.upper := by
  obtain ⟨_, _, work, val, _⟩ := wordFits_sound h
  exact ⟨Nat.le_trans (a.paid args) work, Nat.le_trans (a.bounded args) val⟩

def loanFits (a b : Loan.Func) : Bool :=
  decide (signatureLoan a = signatureLoan b ∧ (b.readOnly = true → a.readOnly = true)) &&
    Loan.fits a b.quote.bill

theorem loanFits_sound {a b : Loan.Func} (h : loanFits a b = true) :
    signatureLoan a = signatureLoan b ∧ (b.readOnly = true → a.readOnly = true) ∧
      ∀ n, a.cost n ≤ b.cost n := by
  simp only [loanFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, Loan.fits_sound h.2⟩

theorem loan_readOnly {a b : Loan.Func} (h : loanFits a b = true)
    (ok : b.readOnly = true) (buf readers args) :
    (a.run buf readers args).1 = buf :=
  a.readOnly_run (a.effect ((loanFits_sound h).2.1 ok)) buf readers args

theorem loan_run {a b : Loan.Func} (h : loanFits a b = true) (buf readers args) :
    (a.execute buf readers args).2.Le (.tick (b.cost (Loan.limit buf readers))) :=
  (a.sound buf readers args).trans (Usage.tick_mono ((loanFits_sound h).2.2 _))

def formulaFits (a b : Stream.Formula) : Bool := a.bound.fits b.bound

theorem formulaFits_sound {a b : Stream.Formula} (h : formulaFits a b = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simpa only [Stream.Formula.bound_eval] using Loan.Bound.fits_sound h n

/-- Reader indices refer to positions in the interface. A uniform ceiling
on the old side is already covered by the one-variable comparison. -/
def ratesFit : Option Stream.Rates → Option Stream.Rates → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => Stream.Rates.fits x y

/-- Each field order named in the interface is a promise. A provider
may also name fields at an unannotated array boundary. -/
def layoutsFit (a b : Stream.RowLayout) : Bool :=
  (b.output.isEmpty || a.output == b.output) &&
    b.inputs.all fun (i,fields) => a.inputs.lookup i == some fields

def streamFits (a b : Stream.Func) : Bool :=
  ((decide (signatureStream a = signatureStream b) && layoutsFit a.rows b.rows) &&
    a.work.bill.fits b.work.bill && a.output.bill.fits b.output.bill) &&
  (ratesFit a.stepRates b.stepRates && ratesFit a.widthRates b.widthRates)

theorem streamFits_sound {a b : Stream.Func} (h : streamFits a b = true) :
    signatureStream a = signatureStream b ∧ ∀ n, a.cost n ≤ b.cost n ∧ a.width n ≤ b.width n := by
  simp only [streamFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, fun n => ⟨Loan.Bound.fits_sound h.1.1.2 n, Loan.Bound.fits_sound h.1.2 n⟩⟩

theorem stream_layout {a b : Stream.Func} (h : streamFits a b = true) :
    (b.rows.output ≠ [] → a.rows.output = b.rows.output) ∧
    ∀ i fields, (i,fields) ∈ b.rows.inputs → a.rows.inputs.lookup i = some fields := by
  simp only [streamFits, Bool.and_eq_true] at h
  have fit := h.1.1.1.2
  simp only [layoutsFit, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq,
    List.all_eq_true] at fit
  exact ⟨fun visible => fit.1.resolve_left visible, fun i fields mem => fit.2 (i,fields) mem⟩

private theorem ratesFit_sound {x y : Option Stream.Rates} {a b : Loan.Bound}
    (h : ratesFit x y = true) (ns : List Nat)
    (common : Stream.amount a x ns ≤ b.eval (ns.foldr max 0)) :
    Stream.amount a x ns ≤ Stream.amount b y ns := by
  cases y with
  | none => exact common
  | some y =>
    cases x with
    | none => contradiction
    | some x => exact Stream.Rates.fits_sound (x := x) (y := y) h _

/-- A successful replacement covers every vector, even when some readers
are empty or orders of magnitude shorter than others. -/
theorem streamFitsAt_sound {a b : Stream.Func} (h : streamFits a b = true) (ns : List Nat) :
    a.costAt ns ≤ b.costAt ns ∧ a.widthAt ns ≤ b.widthAt ns := by
  have bound : ∀ k ∈ ns, k ≤ ns.foldr max 0 := Stream.longest_le.mp (Nat.le_refl _)
  have all := (streamFits_sound h).2 (ns.foldr max 0)
  simp only [streamFits, Bool.and_eq_true] at h
  exact ⟨ratesFit_sound h.2.1 ns (Nat.le_trans (a.costAt_le ns bound) all.1),
    ratesFit_sound h.2.2 ns (Nat.le_trans (a.widthAt_le ns bound) all.2)⟩

theorem stream_runAt {a b : Stream.Func} (h : streamFits a b = true)
    (rs : Stream.Readers) (args : List Scalar.Word) :
    let ns := rs.map List.length
    (a.pass rs args).2.Le (.tick (b.costAt ns)) ∧ (a.pass rs args).1.sink.high ≤ b.widthAt ns := by
  obtain ⟨work, width⟩ := streamFitsAt_sound h (rs.map List.length)
  obtain ⟨steps, peak⟩ := a.pass_priced rs args
  exact ⟨steps.trans (Usage.tick_mono work), Nat.le_trans peak width⟩

theorem stream_run {a b : Stream.Func} (h : streamFits a b = true)
    (rs : Stream.Readers) (args : List Scalar.Word) (n : Nat) (ok : ∀ xs ∈ rs, xs.length ≤ n) :
    (a.pass rs args).2.Le (.tick (b.cost n)) ∧ (a.run rs args).1.length ≤ b.width n := by
  obtain ⟨work, width⟩ := (streamFits_sound h).2 n
  exact ⟨(a.work_bounded rs args n ok).trans (Usage.tick_mono work),
    Nat.le_trans (a.bounded rs args n ok) width⟩

def covers {α : Type} (fits : α → α → Bool) (impl spec : List α) : Bool :=
  spec.all fun b => impl.any fun a => fits a b

theorem covers_sound {α : Type} {fits : α → α → Bool} {impl spec : List α}
    (h : covers fits impl spec = true) (b : α) (hb : b ∈ spec) :
    ∃ a ∈ impl, fits a b = true :=
  List.any_eq_true.mp (List.all_eq_true.mp h b hb)

def compatible (impl spec : Library) : Bool :=
  covers wordFits impl.words spec.words && covers loanFits impl.loans spec.loans &&
    covers streamFits impl.streams spec.streams

private def missing (lib : Library) (kind key : String) : String :=
  if lib.names.contains key then s!"'{key}' must remain a {kind}" else s!"missing {kind} '{key}'"

def reason (impl spec : Library) : String := Id.run do
  for b in spec.words do
    let some a := impl.words.find? (·.name == b.name) | return missing impl "word function" b.name
    if a.params.length != b.params.length then return s!"'{b.name}' changed arity"
    if a.cost > b.cost then return s!"'{b.name}' price {a.cost} exceeds {b.cost}"
    if a.upper > b.upper then return s!"'{b.name}' result bound {a.upper} exceeds {b.upper}"
    unless a.preserves b do return s!"'{b.name}' exact result unproved{b.exactText}"
  for b in spec.loans do
    let some a := impl.loans.find? (·.name == b.name) | return missing impl "loan" b.name
    if signatureLoan a != signatureLoan b then return s!"'{b.name}' changed loan signature"
    if b.readOnly && !a.readOnly then return s!"'{b.name}' requires a read-only target"
    unless loanFits a b do return s!"'{b.name}' price unproved ({a.formula} <= {b.formula})"
  for b in spec.streams do
    let some a := impl.streams.find? (·.name == b.name) | return missing impl "stream" b.name
    if signatureStream a != signatureStream b then return s!"'{b.name}' changed stream signature"
    unless layoutsFit a.rows b.rows do return s!"'{b.name}' changed the record fields or their order"
    unless a.work.bill.fits b.work.bill && ratesFit a.stepRates b.stepRates do
      return s!"'{b.name}' pass price unproved ({a.formula} <= {b.formula})"
    unless a.output.bill.fits b.output.bill && ratesFit a.widthRates b.widthRates do
      return s!"'{b.name}' width unproved ({a.widthFormula} <= {b.widthFormula})"
  return "incompatible exports"

end Replacement

open Replacement

def against (new old : Library) : Except String String :=
  if compatible new old then
    .ok s!"checked signatures and upper bounds for {old.names.length} exports (exact words and read-only loans checked where specified)"
  else .error (reason new old)

theorem against_sound {new old : Library} {msg : String} (h : against new old = .ok msg) :
    (∀ b ∈ old.words, ∃ a ∈ new.words, a.name = b.name ∧ a.params.length = b.params.length ∧
      a.cost ≤ b.cost ∧ a.upper ≤ b.upper ∧ ExactResult a b) ∧
    (∀ b ∈ old.loans, ∃ a ∈ new.loans, signatureLoan a = signatureLoan b ∧
      (b.readOnly = true → a.readOnly = true) ∧ ∀ n, a.cost n ≤ b.cost n) ∧
    (∀ b ∈ old.streams, ∃ a ∈ new.streams, signatureStream a = signatureStream b ∧
      ∀ n, a.cost n ≤ b.cost n ∧ a.width n ≤ b.width n) := by
  unfold against at h
  split at h
  · rename_i ok
    simp only [compatible, Bool.and_eq_true] at ok
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, yes⟩ := covers_sound ok.1.1 b hb
      exact ⟨a, ha, wordFits_sound yes⟩
    · intro b hb
      obtain ⟨a, ha, yes⟩ := covers_sound ok.1.2 b hb
      exact ⟨a, ha, loanFits_sound yes⟩
    · intro b hb
      obtain ⟨a, ha, yes⟩ := covers_sound ok.2 b hb
      exact ⟨a, ha, streamFits_sound yes⟩
  · contradiction

end Lorenz.Modules
