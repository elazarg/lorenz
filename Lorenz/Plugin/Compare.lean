import Lorenz.Plugin.Agreement
import Lorenz.Plugin.Chain.Relink
import Lorenz.Stream.Transducer
import Lorenz.Loan.Transition

/-! A sufficient check for matching admissions and offers. The ordinary
relinker remains available when new behavior is intended. -/
namespace Lorenz.Plugin
open Stream.Transducer

private def recognize (e : Entry) : Except String (Scan e.provider) := do
  let some q := read? e.provider
    | throw s!"cannot prove matching offers for '{e.provider.name}', expected one forward scan with one final emit per visit and a literal validity word"
  return q

/-- Corresponding state slots are the word parameters followed by the
reader length. Both stages may rename every slot, including the binder. -/
def Entry.compare (a b : Entry) : Except String (PLift (a.service.Same b.service)) := do
  let x ← recognize a
  let y ← recognize b
  if p : a.provider.params.length = b.provider.params.length then
    if ok : x.flag = y.flag then
      let some law := x.edit.sameBy? y.edit x.key y.key x.result y.result x.keys y.keys
        | throw s!"cannot prove matching output and next state for each visit of '{a.provider.name}'"
      return ⟨by
        refine ⟨by simp [service,x.one,y.one],p,?_⟩
        intro rs args n m
        have one : rs.length = 1 := by simpa [service,x.one] using n
        obtain ⟨xs,rfl⟩ := List.length_eq_one_iff.mp one
        have same := law.down _ _ xs ((x.start xs args m).trans (y.start xs args (m.trans p)).symm)
        simp only [service,offer,x.run,y.run,ok,same]⟩
    else throw s!"cannot prove matching validity for '{a.provider.name}'"
  else throw "different plugin word arities"

private def changedGate :=
  "cannot prove identical admission gates, pin the client budget to keep the original thresholds"

def Entry.compareGates {a b : Entry} (ok : b.covers a = true) :
    Except String (PLift (a.Agrees b)) := do
  if rev : a.covers b then
    let law ← a.compare b
    return ⟨⟨law.down,same_gates rev ok⟩⟩
  else throw changedGate

def Chain.compareGates {a b : Chain} (ok : b.covers a = true) :
    Except String (PLift (a.Agrees b)) := do
  if rev : a.covers b then
    let first ← a.first.compare b.first
    let last ← a.last.compare b.last
    return ⟨⟨compose first.down last.down,same_gates rev ok⟩⟩
  else throw changedGate

end Lorenz.Plugin
