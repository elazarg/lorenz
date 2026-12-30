import Lorenz.Plugin.Entry
import Lorenz.Project
import Lorenz.Replace

/-!
# A host entry for a checked stream

The stream determines the reader and word parameters. An optional
client budget fixes the admission threshold even across a cheaper
provider. It can only increase the allowance relative to that provider.
-/
namespace Lorenz.Plugin
open Scalar.Parse

/-- Client names denote positions. They remain bound to the same arguments
when the provider renames its formal readers. -/
private def aliases (f : Stream.Func) : Parser (List String) := do
  unless ← accept "(" do return []
  let mut names := []
  for _ in f.readers do
    if !names.isEmpty then expect ","
    let key ← name
    if names.contains key then throw s!"duplicate plugin reader '{key}'"
    names := key :: names
  expect ")"
  return names.reverse

open Stream.Budget (Ceiling)

private def diagonal : Ceiling → Loan.Bound
  | .common b => b
  | .readers p => Stream.Rates.uniform p

/-- Carry the provider's evidence up to the client's larger reservation.
Comparing the uniform ceilings alone would lose the input order. -/
private def pin {b work arity bill} (key metric : String) (names : List String)
    (provider : Option (Stream.RateQuote b work arity bill)) :
    (target : Ceiling) → Except String (Option (Stream.RateQuote b work arity (diagonal target)))
  | .common _ => .ok none
  | .readers p => do
    let some q := provider
      | throw s!"'{key}' needs a published {metric} price in reader lengths"
    if scope : Stream.Rates.scoped arity p = true then
      if fits : Stream.Rates.fits q.rates p = true then
        return some ⟨p, scope, rfl, fun len =>
          Nat.le_trans (q.covers len) (Stream.Rates.fits_sound fits len)⟩
      let showPrice := Stream.Rates.render names
      throw s!"cannot prove '{key}' {metric} estimate {showPrice q.rates} ≤ {showPrice p}"
    throw "reader index outside plugin signature"

private def contract (f : Stream.Func) (names : List String) : Parser Stream.Func := do
  unless ← accept "budget" do return f
  expect "steps"
  let u ← Stream.Budget.ceiling names
  expect "width"
  let v ← Stream.Budget.ceiling names
  let bySteps ← pin f.name "pass step" names f.bySteps u
  let byWidth ← pin f.name "width" names f.byWidth v
  if work : f.work.bill.fits (diagonal u) = true then
    if room : f.output.bill.fits (diagonal v) = true then
      return { f with
        work := f.work.publish (diagonal u) work
        output := f.output.publish (diagonal v) room
        bySteps, byWidth }
    else throw s!"cannot prove '{f.name}' width estimate {f.output.bill} ≤ {diagonal v}"
  else throw s!"cannot prove '{f.name}' pass step estimate {f.work.bill} ≤ {diagonal u}"

private def source (lib : Modules.Library) : Parser Entry := do
  expect "plugin"
  let key ← name
  let some f := lib.streams.find? (·.name == key) | throw s!"unknown stream '{key}'"
  let readers ← aliases f
  expect "upto"
  let raw ← pop
  let some bound := Scalar.word? raw | throw "expected a 32-bit input word count"
  let provider ← contract f readers
  expect "publish"
  expect "with"
  expect "quota"
  let token ← Named.quotaLabel
  unless token == "Calls" do throw "publish consumes quota(Calls)"
  expect ";"
  if positive : 0 < provider.readers.length then
    if flag : provider.returnsWord = true then
      return ⟨provider,bound.toNat,positive,flag⟩
    else throw s!"'{key}' must return a validity word"
  else throw s!"'{key}' must have at least one input array"

def parse (root : Modules.Project) : Except String Entry := do
  let (e,rest) ← (source root.lib).run root.tail root.site.report
  unless rest.isEmpty do throw (root.site.report rest "unexpected tokens after plugin entry")
  return e

/-- Check the entry itself after rebuilding its import graph. The
second test covers the effective client prices as well as the stream
signature. The library check still applies to all exports. -/
def Entry.covers (a b : Entry) : Bool :=
  decide (b.limit ≤ a.limit) && Modules.Replacement.streamFits a.provider b.provider

theorem Entry.covers_sound {a b : Entry} (h : a.covers b = true) :
    a.provider.readers.length = b.provider.readers.length ∧
    a.provider.params.length = b.provider.params.length ∧
    ∀ ns budget, b.admitted ns budget = true → a.admitted ns budget = true := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨sig,_⟩ := Modules.Replacement.streamFits_sound h.2
  have le := Modules.Replacement.streamFitsAt_sound h.2
  exact ⟨congrArg Modules.Replacement.Signature.readers sig,
    congrArg Modules.Replacement.Signature.words sig, fun _ budget =>
    a.admitted_of_replacement budget b h.1 le⟩

theorem Entry.same_gates {a b : Entry} (ab : a.covers b = true) (ba : b.covers a = true)
    (ns : List Nat) (budget : Budget) : a.admitted ns budget = b.admitted ns budget :=
  Bool.eq_iff_iff.mpr ⟨(covers_sound ba).2.2 ns budget, (covers_sound ab).2.2 ns budget⟩

end Lorenz.Plugin
