import Proofs.AllowanceInstall

/-!
# Pricing an installed policy before reading the control word

The worker omits `--words`. Compute the operation row with the same
certificate and empty argument list as the checker. Later the lookup
guest receives an arbitrary actual control word.
-/
namespace Lorenz.Library.Allowance
open Plugin Scalar

/-- One guest column of the table emitted by `certify --quote-table`. -/
def Policy.operations (p : Policy) (n : Nat) : Nat :=
  (Pipeline.Artifact.mk p.binary p.checked).opsAt [n] []

/-- The invocation and the price use the same submitted bytes. The
word-independent price covers the invocation, even on early exits. -/
theorem Policy.operations_bound (p : Policy) (batch : List Word)
    (control steps cells frames calls : Word) (mem : Memory.Words)
    (lookup : Lookup.Host) (host : Delivery.Host)
    (len : batch.length < 2^32) (loaded : Memory.Contains mem 0 batch) :
    (Lookup.invoke spec {} p.checked.image p.binary mem [BitVec.ofNat 32 batch.length]
      steps cells frames calls [control] lookup host).2.ops ≤ p.operations batch.length := by
  have ran := (p.execute batch control steps cells frames calls mem lookup host len
    (fun _ => loaded)).1
  have bound := Lookup.request spec {} p.checked.toPrepared [batch] [control]
    steps cells frames calls lookup host (by simpa [span,sizes]) p.readers.symm p.params.symm
    [] (Or.inl rfl)
  simp only [sizes,List.map_cons,List.map_nil,p.outcome] at bound
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun z => z.2.ops) ran)) bound.1.1

/-- Use the exact certificate that generated the submitted table. A
deployment cap alone does not identify all length-specific prices. -/
private theorem bindImage (p : Policy) {bs : ByteArray} {ports : Ports}
    {query : Option Lookup.Spec} (a : Pipeline.Certificate p.code bs ports query)
    (hp : ports = {}) (hq : query = some spec) :
    ∃ q : Policy, q.code = p.code ∧ q.binary = bs ∧ q.cap = a.bill ∧ q.rate = p.rate ∧
      ∀ n, q.operations n = (Pipeline.Artifact.mk bs a).opsAt [n] [] := by
  subst ports query
  exact ⟨{p with binary := bs,checked := a,cap := a.bill,bill := rfl},
    rfl,rfl,rfl,rfl,fun _ => rfl⟩

namespace Records

private theorem quoted (n : Nat) :
    fieldClient.parsed.quote [n] [] = (policy.rate n,min 256 (n/2) + 1) := by
  have ports : fieldClient.parsed.ports = {} := by rw [fieldParsed,parsed]
  have edge : fieldClient.parsed.lookup = some spec := by rw [fieldParsed,parsed]
  have same : pipeline.quote [n] [] = pipeline.quote [n] [0] := by
    obtain ⟨_,_,_,_,_,_,_,_,front,back⟩ := signature
    simp only [pipeline,Pipeline.quote,Pipeline.amounts,Pipeline.stages,
      Entry.handoffWidth,front,back,Option.bind_none]
    <;> rfl
  simp only [Lookup.Client.quote,fieldPriced,edge,ports,request_calls]
  exact Prod.ext (same.trans (policy.price n 0)) rfl

/-- All five columns used by the worker follow from strict fitting
against the Rows client and certification of the submitted image. -/
theorem installs_table {st provider key} (s : Fit.Change st provider key true)
    (anchor : Lookup.parse s.client = .ok fieldClient.parsed)
    {b : Lookup.Client} (parsedNew : Lookup.parse s.candidate = .ok b)
    {p : Pipeline} (pricedNew : b.priced = .inr p)
    {bs : ByteArray} (image : Pipeline.Certificate p bs b.ports b.lookup) :
    ∃ q : Policy, q.code = p ∧ q.binary = bs ∧ q.cap = image.bill ∧ q.rate = policy.rate ∧
      ∀ n, b.quote [n] [] = (q.rate n,min 256 (n/2) + 1) ∧
        q.operations n = (Pipeline.Artifact.mk bs image).opsAt [n] [] := by
  obtain ⟨q,code,_,_,rate⟩ := installs s anchor parsedNew pricedNew image
  subst p
  obtain ⟨x,y,hx,hy,ports,edge,_⟩ := Lookup.relink_gates s.gates
  have left := Except.ok.inj (hx.symm.trans anchor)
  have right := Except.ok.inj (hy.symm.trans parsedNew)
  subst x y
  rw [fieldParsed,parsed] at ports edge
  obtain ⟨r,eq,bytes,bill,cost,rows⟩ := bindImage q image ports.symm edge.symm
  refine ⟨r,eq,bytes,bill,cost.trans rate,?_⟩
  obtain ⟨u,v,hu,hv,prices⟩ := Lookup.relink_quote s.gates
  have a := Except.ok.inj (hu.symm.trans anchor)
  have z := Except.ok.inj (hv.symm.trans parsedNew)
  subst u v
  intro n
  exact ⟨by rw [← prices,quoted,cost,rate],rows n⟩

end Records
end Lorenz.Library.Allowance
