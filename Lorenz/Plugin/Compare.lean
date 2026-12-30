import Lorenz.Plugin.Agreement
import Lorenz.Plugin.Chain.Relink
import Lorenz.Stream.Correspondence
import Lorenz.Stream.Identity

/-! A sufficient check for matching admissions and offers. The ordinary
relinker remains available when new behavior is intended. -/
namespace Lorenz.Plugin
open Stream.Transducer

/- Bound the initial walks over the resolved trees too. A short Lean
value can represent a very large tree by sharing both arms of a node.
The separate symbolic budget covers the results of substitution. -/
namespace Compare

open Scalar

mutual
private def expression (e : Expr) : Check Unit := do
  visit
  match e with
  | .lit _ | .var _ => pure ()
  | .unary _ x => expression x
  | .bin _ x y => expression x; expression y
  | .select c x y => expression c; expression x; expression y
  | .call _ args => arguments args

private def arguments : Args → Check Unit
  | .nil => pure ()
  | .cons x xs => do expression x; arguments xs
end

private def scan : Stream.Scan → Check Unit
  | .merge _ _ _ _ p _ => expression p
  | _ => pure ()

private def size (b : Stream.Block) : Check Unit := do
  visit
  match b with
  | .skip => pure ()
  | .step a =>
    match a with
    | .emit e | .finish e | .assign _ e => expression e
    | .update i _ e _ => expression i; expression e
    | .advance s => scan s
    | _ => pure ()
  | .seq x y => size x; size y
  | .branch c x y =>
    match c with
    | .cond e | .probe _ e _ => expression e
    | .running => pure ()
    size x
    size y
  | .scan s x => scan s; size x

def fits (b : Stream.Block) : Bool := ((size b).run 32768).isSome

end Compare

private def recognize (e : Entry) : Except String (Scan e.provider) := do
  let some q := read? e.provider
    | throw s!"cannot prove matching offers for '{e.provider.name}', expected one forward scan with at most one emission per visit"
  return q

/-- The two signatures may rename every slot, including the binder. -/
def Entry.compare (a b : Entry) : Except String (PLift (a.service.Same b.service)) := do
  unless Compare.fits a.provider.body && Compare.fits b.provider.body do
    throw "cannot prove matching offers within the stream comparison limit"
  if let some ⟨rd,words,run⟩ := Stream.Identity.check? a.provider b.provider then
    return ⟨⟨congrArg List.length rd,congrArg List.length words,
      fun rs args _ _ => by simp only [service,offer,run]⟩⟩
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
