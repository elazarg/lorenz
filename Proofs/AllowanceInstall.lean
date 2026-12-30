import Proofs.AllowanceRows
import Lorenz.Plugin.Fit

/-!
# Installing a new payment policy without naming its algorithm

A strict relink proves equal receipts against the reference at every
grant. At the reference rate both admission gates open, so this also
proves the new policy implements the payment model. The replacement
supplies its own binary certificate and pays its own instruction bill.
-/
namespace Lorenz.Library.Allowance
open Plugin Scalar

/-- Reuse a trusted payment contract through a checked change. No code,
cost formula or algorithm of the new supplier appears in the premises. -/
def Policy.install (p : Policy) {a b : Lookup.Client} (c : Lookup.Change a b true)
    (base : c.before.pipeline = p.code) (query : c.spec = spec) (ports : a.ports = {})
    {bytes : ByteArray} (image : Pipeline.Certificate c.after.pipeline bytes {} (some spec)) :
    Policy := by
  have reverse := (c.same rfl).reverse
  have old := of_decide_eq_true (Bool.and_eq_true_iff.mp reverse).1
  have new := of_decide_eq_true (Bool.and_eq_true_iff.mp c.compatible).1
  have shape := Pipeline.covers_sound c.compatible
  refine ⟨c.after.pipeline,bytes,image,image.bill,rfl,
    shape.1.trans (base ▸ p.readers),shape.2.1.trans (base ▸ p.params),
    (Nat.le_antisymm old.1 new.1).trans (base ▸ p.limit),
    new.2.trans (base ▸ p.caps),p.rate,?_,?_⟩
  · intro n control
    rw [← c.quote_eq reverse,base,p.price]
  intro batch small control calls lookup host
  let funds := p.rate batch.length
  have admitted : c.before.pipeline.admitted [batch.length] [control] funds = true := by
    rw [base,p.admitted]
    exact ⟨small,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  have funded := c.admission [batch.length] [control] funds admitted
  have same := c.receipt_eq [batch] [control] funds calls lookup host
    (by rw [base,p.readers]; rfl) (by rw [base,p.params]; rfl)
  simp only [Lookup.run,sizes,List.map_cons,List.map_nil,admitted,funded,
    ite_true,← c.ports,ports,query] at same
  rw [base] at same
  exact same.symm.trans (p.correct batch small control calls lookup host)

private theorem endpoints {p : Pipeline} {bytes : ByteArray} {ports : Ports}
    {query : Option Lookup.Spec} (a : Pipeline.Certificate p bytes ports query)
    (hp : ports = {}) (hq : query = some spec) :
    ∃ b : Pipeline.Certificate p bytes {} (some spec), b.bill = a.bill := by
  subst ports query
  exact ⟨a,rfl⟩

/-- The host fixes the field-based client in the Rows proof. Any
supplier that passes --fit --same and whose submitted bytes certify for
the resulting pipeline inherits its price and payment semantics. -/
theorem Records.installs {st provider key} (s : Fit.Change st provider key true)
    (anchor : Lookup.parse s.client = .ok fieldClient.parsed)
    {b : Lookup.Client} (parsedNew : Lookup.parse s.candidate = .ok b)
    {p : Pipeline} (pricedNew : b.priced = .inr p)
    {bytes : ByteArray} (image : Pipeline.Certificate p bytes b.ports b.lookup) :
    ∃ q : Policy, q.code = p ∧ q.binary = bytes ∧ q.cap = image.bill ∧ q.rate = policy.rate := by
  obtain ⟨x,y,hx,hy,changes⟩ := Lookup.relink_sound s.gates
  have a := Except.ok.inj (hx.symm.trans anchor)
  have z := Except.ok.inj (hy.symm.trans parsedNew)
  subst x y
  have query : fieldClient.parsed.lookup = some spec := by rw [fieldParsed,parsed]
  have ports : fieldClient.parsed.ports = {} := by rw [fieldParsed,parsed]
  rcases changes with ⟨absent,_⟩ | ⟨c,_⟩
  · cases query.symm.trans absent
  have orig : c.before.pipeline = policy.code := Sum.inr.inj (c.priced.symm.trans fieldPriced)
  have changed := Sum.inr.inj (c.repriced.symm.trans pricedNew)
  subst p
  have edge := Option.some.inj (c.original.symm.trans query)
  obtain ⟨checked,bill⟩ := endpoints image (c.ports.symm.trans ports)
    (c.replacement.trans (congrArg some edge))
  exact ⟨policy.install c orig edge ports checked,rfl,rfl,bill,rfl⟩

end Lorenz.Library.Allowance
