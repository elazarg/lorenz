import Lorenz.Plugin.Delivery.Source
import Lorenz.Plugin.Delivery.Protocol
import Lorenz.Plugin.Pipeline.Compare

/-!
# Replacing a provider behind named publication imports

Compare the effective gates including the reserve for fallback calls.
A strict check also compares the offer. Equal offers and ordered ports
give the same complete receipt for every credit balance and host reply.
-/
namespace Lorenz.Plugin.Delivery
open Scalar

namespace Priced

def service : Entry ⊕ Pipeline → Service
  | .inl e => e.service
  | .inr c => c.service

def admitted : Entry ⊕ Pipeline → List Nat → List Word → Budget → Bool
  | .inl e => fun ns _ => e.admitted ns
  | .inr c => c.admitted

def covers : Entry ⊕ Pipeline → Entry ⊕ Pipeline → Bool
  | .inl a, .inl b => a.covers b
  | .inr a, .inr b => a.covers b
  | _, _ => false

variable {a b : Entry ⊕ Pipeline}

theorem covers_sound (ok : covers a b) :
    (service a).readers = (service b).readers ∧ (service a).params = (service b).params ∧
    ∀ ns args budget, admitted b ns args budget → admitted a ns args budget := by
  cases a <;> cases b <;> try contradiction
  · obtain ⟨rd,words,gate⟩ := Entry.covers_sound ok
    exact ⟨rd,words,fun ns _ => gate ns⟩
  · exact Pipeline.covers_sound ok

abbrev Agrees (a b : Entry ⊕ Pipeline) :=
  Agreement (service a) (service b) (admitted a) (admitted b)

def compareGates : (a b : Entry ⊕ Pipeline) → covers b a → Except String (PLift (Agrees a b))
  | .inl x, .inl y, ok => do
    let law ← Entry.compareGates (a := x) (b := y) ok
    return ⟨⟨law.down.toSame,by funext ns _ budget; exact law.down.gates ns budget⟩⟩
  | .inr x, .inr y, ok => Pipeline.compareGates (a := x) (b := y) ok
  | .inl _, .inr _, h | .inr _, .inl _, h => nomatch h

end Priced

def Client.service (c : Client) := Priced.service c.priced
def Client.admitted (c : Client) := Priced.admitted c.priced

def Client.publication (c : Client) (rs : Stream.Readers) (args : List Word) (b : Budget) :=
  match c.priced with
  | .inl e => e.publication rs args b
  | .inr p => p.publication rs args b

def Client.receipt (c : Client) (rs : Stream.Readers) (args : List Word) (b : Budget)
    (calls : Nat) (host : Host) :=
  finish c.ports (c.publication rs args b) calls host

theorem Client.publication_eq (c : Client) (rs : Stream.Readers) (args : List Word) (b : Budget) :
    c.publication rs args b =
      if c.admitted (sizes rs) args b then
        ((c.service.offer rs args).map Publication.offer).getD .invalid
      else .denied := by
  unfold publication admitted service
  cases c.priced <;> rfl

structure Change {files provider key} (s : Named.Rebuilt files provider key) (strict : Bool) where
  before : Client
  after : Client
  original : parse s.client = .ok before
  replacement : parse s.candidate = .ok after
  ports : before.ports = after.ports
  compatible : Priced.covers after.priced before.priced
  same : strict → Priced.Agrees before.priced after.priced

variable {files provider key} {s : Named.Rebuilt files provider key} {strict : Bool}

def change (s : Named.Rebuilt files provider key) (strict : Bool) : Except String (Change s strict) :=
  match x : parse s.client, y : parse s.candidate with
  | .error msg, _ => .error msg
  | _, .error msg => .error s!"relinked client: {msg}"
  | .ok a, .ok b =>
    if ports : a.ports = b.ports then
      if ok : Priced.covers b.priced a.priced then
        if check : strict then do
          let law ← Priced.compareGates a.priced b.priced ok
          return ⟨a,b,x,y,ports,ok,fun _ => law.down⟩
        else .ok ⟨a,b,x,y,ports,ok,fun h => (check h).elim⟩
      else match a.source with
        | .inl _ => .error "relinked plugin does not preserve the input interface and resource ceilings"
        | .inr _ => .error "relinked plugin does not preserve all stage signatures, handoff caps and resource ceilings"
    else .error "relinked plugin changed the ordered publication destinations"

namespace Change

def reverse (c : Change s strict) : Bool := Priced.covers c.before.priced c.after.priced

theorem admission (c : Change s strict) (ns : List Nat) (args : List Word) (b : Budget) :
    c.before.admitted ns args b → c.after.admitted ns args b :=
  (Priced.covers_sound c.compatible).2.2 ns args b

theorem identical (c : Change s strict) (rev : c.reverse)
    (ns : List Nat) (args : List Word) (b : Budget) :
    c.before.admitted ns args b = c.after.admitted ns args b :=
  Bool.eq_iff_iff.mpr ⟨c.admission ns args b,(Priced.covers_sound rev).2.2 ns args b⟩

/-- Includes denial, invalid input, exhausted credit, and interruption
at any port, as well as acceptance and refusal. -/
theorem receipt_eq (c : Change s true) (rs : Stream.Readers) (args : List Word)
    (b : Budget) (calls : Nat) (host : Host)
    (count : rs.length = c.before.service.readers) (arity : args.length = c.before.service.params) :
    c.before.receipt rs args b calls host = c.after.receipt rs args b calls host := by
  have law := c.same rfl
  have gate : c.before.admitted = c.after.admitted := law.gateEq
  have offer : c.before.service.offer rs args = c.after.service.offer rs args :=
    law.offer rs args count arity
  simp only [Client.receipt,Client.publication_eq,c.ports,gate,offer]

end Change

/-- The command returns the reverse comparison to distinguish unchanged
gates from a one-way refinement. -/
def relink (s : Named.Rebuilt files provider key) (strict : Bool) : Except String Bool :=
  (change s strict).map Change.reverse

theorem relink_sound {reverse : Bool} (ok : relink s strict = .ok reverse) :
    ∃ c : Change s strict, c.reverse = reverse := by
  unfold relink at ok
  cases h : change s strict with
  | error msg => rw [h] at ok; contradiction
  | ok c => rw [h] at ok; exact ⟨c,Except.ok.inj ok⟩

end Lorenz.Plugin.Delivery
