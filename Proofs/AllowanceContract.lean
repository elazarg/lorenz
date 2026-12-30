import Proofs.AllowanceBytes
import Proofs.AllowanceModel
import Proofs.AllowanceReport

/-!
# The public contract for a payment policy

A rate and an admission test alone do not specify the policy. A
substitute must also implement the same grouping, response to missing
data, and ordered effects on every admitted input.
-/
namespace Lorenz.Library.Allowance
open Plugin Scalar

/-- The admitted transaction, including the exact request log. -/
def model (batch : List Word) (control : Word) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) : Lookup.Receipt :=
  match group batch control with
  | none => Lookup.stopped .malformed
  | some xs =>
    let r := Lookup.fill spec lookup xs calls
    match r.result with
    | .stop why => Lookup.stopped why r.queries
    | .done ys =>
      ⟨r.queries, Delivery.finish {} (((report ys).map Publication.offer).getD .invalid)
        (r.remaining calls) host⟩

/-- Sufficient local laws for the complete exchange. The report law
is needed only at lengths allowed by the lookup protocol. -/
theorem action_of_offers (e t : Entry) (batch : List Word) (control : Word)
    (calls : Nat) (lookup : Lookup.Host) (host : Delivery.Host)
    (reads : e.provider.readers.length = 1) (params : e.provider.params.length = 1)
    (offer : e.offer [batch] [control] = group batch control)
    (reports : ∀ ys : List Word, ys.length ≤ 768 → t.offer [ys] [] = report ys) :
    Lookup.action spec {} (.more e (.last t)) [batch] [control] calls lookup host =
      model batch control calls lookup host := by
  simp only [Lookup.action,reads,params,List.take_succ_cons,
    List.take_zero,List.drop_succ_cons,List.drop_zero,offer,model]
  cases group batch control with
  | none => rfl
  | some rows =>
    simp only [Lookup.after]
    cases h : (Lookup.fill spec lookup rows calls).result with
    | stop => rfl
    | done ys =>
      have ok := Lookup.fill_valid h
      have len := Lookup.fill_length h
      change rows.length % 3 = 0 ∧ rows.length / 3 ≤ 256 at ok
      simp only [Lookup.send,Pipeline.offer,reports ys (by omega)]

theorem action_of_group (e : Entry) (batch : List Word) (control : Word) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host)
    (reads : e.provider.readers.length = 1) (params : e.provider.params.length = 1)
    (offer : e.offer [batch] [control] = group batch control) :
    Lookup.action spec {} (.more e (.last last)) [batch] [control] calls lookup host =
      model batch control calls lookup host :=
  action_of_offers e last batch control calls lookup host reads params offer
    (fun ys _ => report_offer last signature.2.1 ys)

theorem staged {c bs ports q} (a : Pipeline.Certificate c bs ports q)
    (xs : List Word) (mem : Memory.Words) (count : c.readers = 1) (ok : Memory.Contains mem 0 xs) :
    Memory.Staged a.image.gate mem [xs] := by
  intro i hi
  change i < c.readers at hi
  rw [count] at hi
  have zero : i = 0 := by omega
  subst i
  simpa [Pipeline.Prepared.image,Pipeline.Prepared.gate,Plan.base,Stream.readAt] using ok

/-- The host may use just the cost function and the public receipt law.
The evidence connects both promises to a particular checked binary. -/
structure Policy where
  code : Pipeline
  binary : ByteArray
  checked : Pipeline.Certificate code binary {} (some spec)
  cap : Wasm.Bill
  bill : checked.bill = cap
  readers : code.readers = 1
  params : code.params = 1
  limit : code.limit = 512
  caps : code.caps = []
  rate : Nat → Budget
  price : ∀ n control, code.quote [n] [control] = rate n
  correct : ∀ batch : List Word, batch.length ≤ 512 → ∀ control calls lookup host,
    Lookup.action spec {} code [batch] [control] calls lookup host =
      model batch control calls lookup host

namespace Policy
variable (p : Policy)

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ (p.rate n).steps ≤ b.steps ∧ (p.rate n).cells ≤ b.cells ∧ (p.rate n).frames ≤ b.frames

theorem admitted (n : Nat) (control : Word) (b : Budget) :
    p.code.admitted [n] [control] b = true ↔ p.Funded n b := by
  rw [Pipeline.admitted_iff,p.price,p.limit,p.caps]
  simp [Within,span,Funded]

def decision (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) : Lookup.Receipt :=
  if p.Funded batch.length b then model batch control calls lookup host else Lookup.denied

theorem outcome (batch : List Word) (control : Word) (b : Budget) (calls : Nat)
    (lookup : Lookup.Host) (host : Delivery.Host) :
    Lookup.run spec {} p.code [batch] [control] b calls lookup host =
      p.decision batch control b calls lookup host := by
  simp only [Lookup.run,sizes,List.map_cons,List.map_nil,p.admitted,decision]
  split
  · next h => exact p.correct batch h.1 _ _ _ _
  · rfl

variable (batch : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (lookup : Lookup.Host) (host : Delivery.Host)

def invoke := (Lookup.invoke spec {} p.checked.image p.binary mem [BitVec.ofNat 32 batch.length]
  steps cells frames calls [control] lookup host).1

theorem execute (len : batch.length < 2^32)
    (loaded : p.Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch) :
    let r := p.decision batch control (allowance steps cells frames) calls.toNat lookup host
    let fee := Lookup.complete (Lookup.tally spec lookup p.checked.image [batch] [control]
      steps cells frames calls) r
    let go := fun w => Lookup.invoke spec {} p.checked.image p.binary mem [BitVec.ofNat 32 batch.length]
      steps cells frames calls [control] lookup host w
    let guard := Lookup.watch spec lookup calls p.code p.checked.image [batch] [control]
    go [] = (some r,fee) ∧ go guard = (some r,fee) ∧ fee.Le p.cap.toCost ∧
      r.spent ≤ calls.toNat ∧ r.spent ≤ 257 := by
  have h := Lookup.deployed p.checked [batch] [control] steps cells frames calls
    (by simpa [span,sizes]) p.readers.symm p.params.symm mem lookup host
    (fun gate => staged p.checked batch mem p.readers (loaded ((p.admitted ..).mp gate)))
    [control] (Or.inr rfl)
  simp only [sizes,List.map_cons,List.map_nil,p.outcome,p.bill] at h
  obtain ⟨plain,watched,fee,ceiling,quota,limit⟩ := h
  exact ⟨plain,watched,fee.trans ceiling,quota,limit⟩

theorem receipt (len : batch.length < 2^32)
    (loaded : p.Funded batch.length (allowance steps cells frames) → Memory.Contains mem 0 batch) :
    p.invoke batch control steps cells frames calls mem lookup host =
      some (p.decision batch control (allowance steps cells frames) calls.toNat lookup host) :=
  congrArg Prod.fst (p.execute batch control steps cells frames calls mem lookup host len loaded).1

/-- No shared choice of price, unused memory or binary is required.
Admission of the same input and agreement on the policy suffice. -/
theorem replacement (q : Policy) (fuel room depth : Word) (other : Memory.Words)
    (before : p.Funded batch.length (allowance steps cells frames))
    (after : q.Funded batch.length (allowance fuel room depth))
    (old : Memory.Contains mem 0 batch) (new : Memory.Contains other 0 batch) :
    q.invoke batch control fuel room depth calls other lookup host =
      p.invoke batch control steps cells frames calls mem lookup host := by
  have len : batch.length < 2^32 := Nat.lt_of_le_of_lt before.1 (by decide)
  rw [q.receipt _ _ _ _ _ _ _ _ _ len (fun _ => new),
    p.receipt _ _ _ _ _ _ _ _ _ len (fun _ => old)]
  rw [decision,decision,ite_eq_left after,ite_eq_left before]

end Policy
end Lorenz.Library.Allowance
