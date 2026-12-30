import Lorenz.Plugin.Lookup.Source
import Lorenz.Plugin.Delivery.Relink

/-!
# Replacing a provider on either side of a lookup

The producer's offer determines the host queries. The consumer has to
agree on every filled array, including ones the producer cannot emit.
Compare the two offers separately and the effective gates together.
-/
namespace Lorenz.Plugin.Lookup
open Scalar

structure Stages where
  producer : Entry
  consumer : Pipeline

def Stages.pipeline (p : Stages) := Pipeline.more p.producer p.consumer

structure Stages.Agrees (a b : Stages) : Prop where
  reverse : a.pipeline.covers b.pipeline
  head : a.producer.service.Same b.producer.service
  tail : a.consumer.service.Same b.consumer.service

private def compare (a b : Stages) (strict : Bool) :
    Except String (PLift (strict → a.Agrees b)) := do
  if check : strict then
    if reverse : a.pipeline.covers b.pipeline then
      let head ← a.producer.compare b.producer
      let tail ← a.consumer.compare b.consumer
      return ⟨fun _ => ⟨reverse,head.down,tail.down⟩⟩
    else throw "cannot prove identical admission gates, pin the client budget to keep the original thresholds"
  else return ⟨fun h => (check h).elim⟩

structure Change (a b : Client) (strict : Bool) where
  spec : Spec
  before : Stages
  after : Stages
  original : a.lookup = some spec
  replacement : b.lookup = some spec
  ports : a.ports = b.ports
  priced : a.priced = .inr before.pipeline
  repriced : b.priced = .inr after.pipeline
  compatible : after.pipeline.covers before.pipeline
  same : strict → before.Agrees after

def change (a b : Client) (strict : Bool) : Except String (Change a b strict) :=
  if ports : a.ports = b.ports then
    if spec : a.lookup = b.lookup then
      match x : a.lookup, y : a.priced, z : b.priced with
      | some s, .inr (.more e t), .inr (.more f u) =>
        let left : Stages := ⟨e,t⟩
        let right : Stages := ⟨f,u⟩
        if ok : right.pipeline.covers left.pipeline then do
          let law ← compare left right strict
          return ⟨s,left,right,x,spec.symm.trans x,ports,y,z,ok,law.down⟩
        else .error "relinked plugin does not preserve all stage signatures, handoff caps and resource ceilings"
      | _, _, _ => .error "lookup requires a producer and a consumer"
    else .error "relinked plugin changed the lookup specification"
  else .error "relinked plugin changed the ordered publication destinations"

namespace Change
variable {a b : Client} {strict : Bool}

def reverse (c : Change a b strict) : Bool := c.before.pipeline.covers c.after.pipeline

theorem admission (c : Change a b strict) (ns : List Nat) (args : List Word) (budget : Budget) :
    c.before.pipeline.admitted ns args budget → c.after.pipeline.admitted ns args budget :=
  (Pipeline.covers_sound c.compatible).2.2 ns args budget

theorem identical (c : Change a b strict) (rev : c.reverse)
    (ns : List Nat) (args : List Word) (budget : Budget) :
    c.before.pipeline.admitted ns args budget = c.after.pipeline.admitted ns args budget :=
  Pipeline.same_gates rev c.compatible ns args budget

/-- Equal published charges include the lookup and fallback reserves.
Private providers can still perform different amounts of work. -/
theorem quote_eq (c : Change a b strict) (rev : c.reverse) (ns : List Nat) (args : List Word) :
    c.before.pipeline.quote ns args = c.after.pipeline.quote ns args := by
  have x := Pipeline.quote_le rev ns args
  have y := Pipeline.quote_le c.compatible ns args
  have steps := Nat.le_antisymm x.1 y.1
  have cells := Nat.le_antisymm x.2 y.2
  simp only [Pipeline.quote] at steps cells ⊢
  rw [steps,cells]

variable (c : Change a b true) (rs : Stream.Readers) (args : List Word)
  (budget : Budget) (calls : Nat) (lookup : Host) (host : Delivery.Host)
  (count : rs.length = c.before.pipeline.readers) (arity : args.length = c.before.pipeline.params)

include count arity

private theorem offers :
    c.before.producer.offer (rs.take c.before.producer.provider.readers.length)
      (args.take c.before.producer.provider.params.length) =
    c.after.producer.offer (rs.take c.before.producer.provider.readers.length)
      (args.take c.before.producer.provider.params.length) := by
  simp only [Stages.pipeline,Pipeline.readers] at count
  simp only [Stages.pipeline,Pipeline.params] at arity
  apply (c.same rfl).head.offer
  · simp only [Entry.service,List.length_take]; omega
  · simp only [Entry.service,List.length_take]; omega

/-- The scan itself agrees, including its stop reason, paid queries and
filled words. This also fixes the exact lookup work and guest charge. -/
theorem scan_eq :
    let observe (p : Stages) :=
      if p.pipeline.admitted (sizes rs) args budget then
        (p.producer.offer (rs.take p.producer.provider.readers.length)
          (args.take p.producer.provider.params.length)).map (fun xs => fill c.spec lookup xs calls)
      else none
    observe c.before = observe c.after := by
  obtain ⟨cut,words,_⟩ := (c.same rfl).head
  simp only [Entry.service] at cut words
  simp only [c.identical (c.same rfl).reverse,← cut,← words,c.offers rs args count arity]

/-- Includes denial, malformed input, missing replies, exhausted credit
and interruption at any lookup or publication. -/
theorem receipt_eq :
    run c.spec a.ports c.before.pipeline rs args budget calls lookup host =
      run c.spec b.ports c.after.pipeline rs args budget calls lookup host := by
  have law := c.same rfl
  obtain ⟨cut,words,_⟩ := law.head
  simp only [Entry.service] at cut words
  have last (ys : List Word) :
      c.before.consumer.offer (ys :: rs.drop c.before.producer.provider.readers.length)
        (args.drop c.before.producer.provider.params.length) =
      c.after.consumer.offer (ys :: rs.drop c.before.producer.provider.readers.length)
        (args.drop c.before.producer.provider.params.length) := by
    apply law.tail.offer
    · have := c.before.consumer.readers_pos
      simp only [Stages.pipeline,Pipeline.readers] at count
      simp only [Pipeline.service,List.length_cons,List.length_drop]
      omega
    · simp only [Stages.pipeline,Pipeline.params] at arity
      simp [Pipeline.service,arity]
  unfold run
  rw [c.identical law.reverse,c.ports]
  simp only [Stages.pipeline,action,← cut,← words,c.offers rs args count arity,
    Lookup.after,send,last]

theorem charges_eq :
    let x := run c.spec a.ports c.before.pipeline rs args budget calls lookup host
    let y := run c.spec b.ports c.after.pipeline rs args budget calls lookup host
    x.queries = y.queries ∧ x.spent = y.spent ∧ x.remaining calls = y.remaining calls := by
  rw [c.receipt_eq rs args budget calls lookup host count arity]
  exact ⟨rfl,rfl,rfl⟩

end Change

variable {files provider key} {s : Named.Rebuilt files provider key} {strict : Bool}

/-- Ordinary plugins retain the existing delivery check. A lookup must
remain on the same edge with the same ordered publication destinations. -/
def relink (s : Named.Rebuilt files provider key) (strict : Bool) : Except String Bool :=
  match parse s.client, parse s.candidate with
  | .error msg, _ => .error msg
  | _, .error msg => .error s!"relinked client: {msg}"
  | .ok a, .ok b =>
    if a.lookup = none ∧ b.lookup = none then Delivery.relink s strict
    else (change a b strict).map Change.reverse

theorem relink_sound {reverse : Bool} (ok : relink s strict = .ok reverse) :
    ∃ a b : Client, parse s.client = .ok a ∧ parse s.candidate = .ok b ∧
      ((a.lookup = none ∧ b.lookup = none ∧ ∃ c : Delivery.Change s strict, c.reverse = reverse) ∨
        ∃ c : Change a b strict, c.reverse = reverse) := by
  unfold relink at ok
  split at ok <;> try contradiction
  rename_i a b x y
  refine ⟨a,b,x,y,?_⟩
  split at ok
  · rename_i plain
    exact .inl ⟨plain.1,plain.2,Delivery.relink_sound ok⟩
  · right
    cases h : change a b strict with
    | error msg => rw [h] at ok; contradiction
    | ok c => rw [h] at ok; exact ⟨c,Except.ok.inj ok⟩

end Lorenz.Plugin.Lookup
