import Lorenz.Plugin.Observable
import Lorenz.Plugin.Relink
import Lorenz.Stream.Correspondence
import Lorenz.Stream.Identity

/-! A sufficient check for matching admissions and offers. The ordinary
relinker remains available when new behavior is intended. -/
namespace Lorenz.Plugin
open Stream.Transducer

def Compare.fits (b : Stream.Block) : Bool := (Stream.Identity.bindings? b).isSome

private def recognize (e : Entry) : Except String (Scan e.provider) := do
  let some q := read? e.provider
    | throw s!"cannot prove matching offers for '{e.provider.name}', stream bodies differ after renaming and the visit comparison needs one forward scan with at most one emission per visit"
  return q

/-- The two signatures may rename every slot, including the binder. -/
def Entry.compare (a b : Entry) : Except String (PLift (a.service.Same b.service)) := do
  let .ok law := Stream.Identity.compare a.provider b.provider
    | throw "cannot prove matching offers within the stream comparison limit"
  if let some ⟨rd,words,run⟩ := law then
    return ⟨⟨rd,words,fun rs args _ _ => by simp only [service,offer,run]⟩⟩
  if let some law := Observable.compare? a b then return law
  let x ← recognize a
  let y ← recognize b
  if p : a.provider.params.length = b.provider.params.length then
    let some law := x.same? y
      | throw s!"cannot prove matching output and next state for each visit of '{a.provider.name}' or its validity test"
    return ⟨by
      refine ⟨by simp [service,x.one,y.one],p,?_⟩
      intro rs args n m
      have one : rs.length = 1 := by simpa [service,x.one] using n
      obtain ⟨xs,rfl⟩ := List.length_eq_one_iff.mp one
      simp only [service,offer,law.down xs args m]⟩
  else throw "different plugin word arities"

private def changedGate :=
  "cannot prove identical admission gates, pin the client budget to keep the original thresholds"

def Entry.compareGates {a b : Entry} (ok : b.covers a = true) (message := changedGate) :
    Except String (PLift (a.Agrees b)) := do
  if rev : a.covers b then
    let law ← a.compare b
    return ⟨⟨law.down,by funext ns budget; exact same_gates rev ok ns budget⟩⟩
  else throw message

end Lorenz.Plugin
