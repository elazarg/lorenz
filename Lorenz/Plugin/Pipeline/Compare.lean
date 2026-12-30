import Lorenz.Plugin.Compare
import Lorenz.Plugin.Pipeline.Relink

/-! Compare every private offer and the external admission gates.
A later pass may receive any list, including an empty intermediate. -/
namespace Lorenz.Plugin.Pipeline
open Scalar

def service (c : Pipeline) : Service := ⟨c.readers,c.params,c.offer⟩

abbrev Agrees (a b : Pipeline) := Agreement a.service b.service a.admitted b.admitted

theorem Agrees.gates {a b : Pipeline} (h : a.Agrees b) (ns : List Nat) (args : List Word)
    (budget : Budget) : a.admitted ns args budget = b.admitted ns args budget := by
  rw [h.gateEq]

/-- A failed pass never calls the remaining services. On success, the
intermediate takes the first slot and the host supplies all others. -/
theorem compose {e f : Entry} {a b : Pipeline} (head : e.service.Same f.service)
    (tail : a.service.Same b.service) : (more e a).service.Same (more f b).service := by
  have cut : e.provider.readers.length = f.provider.readers.length := head.readers
  have words : e.provider.params.length = f.provider.params.length := head.params
  have rd : a.readers = b.readers := tail.readers
  have paramsEq : a.params = b.params := tail.params
  refine ⟨by simp [service,readers,cut,rd],by simp [service,params,words,paramsEq],?_⟩
  intro rs args count arity
  change rs.length = e.provider.readers.length + (a.readers - 1) at count
  change args.length = e.provider.params.length + a.params at arity
  have first := head.offer (rs.take e.provider.readers.length) (args.take e.provider.params.length)
    (by simp only [Entry.service,List.length_take]; omega)
    (by simp only [Entry.service,List.length_take]; omega)
  simp only [Entry.service] at first
  simp only [service,offer,← cut,← words,first]
  cases f.offer (rs.take e.provider.readers.length) (args.take e.provider.params.length) with
  | none => rfl
  | some xs =>
    apply tail.offer (xs :: rs.drop e.provider.readers.length) (args.drop e.provider.params.length)
    · have := a.readers_pos
      simp only [service,List.length_cons,List.length_drop]
      omega
    · simp [service,arity]

theorem Agrees.run {a b : Pipeline} (h : a.Agrees b) (rs : Stream.Readers)
    (args : List Word) (budget : Budget) (calls : Nat) (host : List Word → Bool)
    (n : rs.length = a.readers) (m : args.length = a.params) :
    a.run rs args budget calls host = b.run rs args budget calls host := by
  have same : a.offer rs args = b.offer rs args := h.offer rs args n m
  unfold Pipeline.run publication
  rw [h.gates,same]

def compare : (a b : Pipeline) → Except String (PLift (a.service.Same b.service))
  | .last x, .last y => x.compare y
  | .more x xs, .more y ys => do
    let head ← x.compare y
    let tail ← compare xs ys
    return ⟨compose head.down tail.down⟩
  | _, _ => throw "different numbers of plugin stages"

def compareGates {a b : Pipeline} (ok : b.covers a = true) :
    Except String (PLift (a.Agrees b)) := do
  if rev : a.covers b then
    let law ← a.compare b
    return ⟨⟨law.down,by funext ns args budget; exact same_gates rev ok ns args budget⟩⟩
  else throw "cannot prove identical admission gates, pin the client budget to keep the original thresholds"

end Lorenz.Plugin.Pipeline
