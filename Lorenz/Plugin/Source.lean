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

private def contract (f : Stream.Func) : Parser Stream.Func := do
  unless ← accept "budget" do return f
  expect "steps"
  let u ← Loan.Elab.ceiling
  expect "width"
  let v ← Loan.Elab.ceiling
  if work : f.work.bill.fits u = true then
    if room : f.output.bill.fits v = true then
      return { f with
        work := f.work.publish u work
        output := f.output.publish v room
        bySteps := none
        byWidth := none }
    else throw s!"cannot prove '{f.name}' width estimate {f.output.bill} ≤ {v}"
  else throw s!"cannot prove '{f.name}' pass step estimate {f.work.bill} ≤ {u}"

private def source (lib : Modules.Library) : Parser Entry := do
  expect "plugin"
  let key ← name
  let some f := lib.streams.find? (·.name == key) | throw s!"unknown stream '{key}'"
  expect "upto"
  let raw ← pop
  let some bound := Scalar.word? raw | throw "expected a 32-bit input word count"
  let provider ← contract f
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
