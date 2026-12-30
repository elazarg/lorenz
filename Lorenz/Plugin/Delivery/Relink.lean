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

/-- The caller supplies the already parsed clients. Both delivery and
lookup proofs then refer to the exact entries used by the compiler. -/
structure Change (before after : Client) (strict : Bool) : Type where
  ports : before.ports = after.ports
  compatible : Priced.covers after.priced before.priced
  same : strict → Priced.Agrees before.priced after.priced

variable {before after : Client} {strict : Bool}

def change (a b : Client) (strict : Bool) : Except String (Change a b strict) :=
  if ports : a.ports = b.ports then
    if ok : Priced.covers b.priced a.priced then
      if check : strict then do
        let law ← Priced.compareGates a.priced b.priced ok
        return ⟨ports,ok,fun _ => law.down⟩
      else .ok ⟨ports,ok,fun h => (check h).elim⟩
    else match a.source with
      | .inl _ => .error "relinked plugin does not preserve the input interface and resource ceilings"
      | .inr _ => .error "relinked plugin does not preserve all stage signatures, handoff caps and resource ceilings"
  else .error "relinked plugin changed the ordered publication destinations"

namespace Change

def reverse (_c : Change before after strict) : Bool := Priced.covers before.priced after.priced

theorem admission (c : Change before after strict) (ns : List Nat) (args : List Word) (b : Budget) :
    before.admitted ns args b → after.admitted ns args b :=
  (Priced.covers_sound c.compatible).2.2 ns args b

theorem identical (c : Change before after strict) (rev : c.reverse)
    (ns : List Nat) (args : List Word) (b : Budget) :
    before.admitted ns args b = after.admitted ns args b :=
  Bool.eq_iff_iff.mpr ⟨c.admission ns args b,(Priced.covers_sound rev).2.2 ns args b⟩

/-- Includes denial, invalid input, exhausted credit, and interruption
at any port, as well as acceptance and refusal. -/
theorem receipt_eq (c : Change before after true) (rs : Stream.Readers) (args : List Word)
    (b : Budget) (calls : Nat) (host : Host)
    (count : rs.length = before.service.readers) (arity : args.length = before.service.params) :
    before.receipt rs args b calls host = after.receipt rs args b calls host := by
  have law := c.same rfl
  have gate : before.admitted = after.admitted := law.gateEq
  have offer : before.service.offer rs args = after.service.offer rs args :=
    law.offer rs args count arity
  simp only [Client.receipt,Client.publication_eq,c.ports,gate,offer]

end Change

/-- The command returns the reverse comparison to distinguish unchanged
gates from a one-way refinement. -/
def relink (before after : Client) (strict : Bool) : Except String Bool :=
  (change before after strict).map Change.reverse

theorem relink_sound {reverse : Bool} (ok : relink before after strict = .ok reverse) :
    ∃ c : Change before after strict, c.reverse = reverse := by
  unfold relink at ok
  cases h : change before after strict with
  | error msg => rw [h] at ok; contradiction
  | ok c => rw [h] at ok; exact ⟨c,Except.ok.inj ok⟩

end Lorenz.Plugin.Delivery
