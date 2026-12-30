import Lorenz.Delivery
import Lorenz.Refund
import Lorenz.Loan.Crossing

/-!
# Stream reservations priced from the public width

A checked width bounds the number of live slots a stream can add. For
each input, lower the limit to that bound in the pricing proof only.
The code, refusal events and offer seen by the compiler stay unchanged.
-/
namespace Lorenz.Named
open Static Store

namespace StreamPrice
variable {xs : Fields} (f : Stream.Func) (key : String) (rs : List (Reader xs))
  (args : Scalar.Args) (limit : Nat)

/-- Two passes, one reservation and dispatch. The planner can decline
before reserving. A failed reservation skips the second pass. -/
private def schedule (work : Loan.Bound) (pre limit : Nat) : Offer :=
  let zero := Offer.ofUsage .zero
  let charge := Offer.mk (.lit pre) .zero .zero
  let pass := Offer.mk work .zero .zero
  let reserve := Offer.ofUsage (price 0 (.request limit))
  let commit := charge.seq (pass.seq zero)
  let attempt := reserve.seq (zero.seq ((commit.seq zero).join zero))
  ((charge.seq pass).seq (attempt.join zero)).invoke

private theorem plan_eq :
    offer (stream f xs key rs args limit).code = schedule f.work.bill args.cost limit := by
  rfl

private theorem growth_eq :
    (infer (stream f xs key rs args limit).code).growth = limit := by
  change 0 + 0 + max (limit + (0 + max ((0+(0+0))+0) 0)) 0 = limit
  simp

private theorem link_eq (e : Providers) :
    (stream f xs key rs args limit).link e = (stream f xs key rs args limit).code := by
  rfl

private theorem schedule_quote (p : Loan.Bound) (k w n : Nat) :
    (schedule p k w).atSize n = (schedule p k 0).quote w n := by
  simp only [schedule, price, Offer.atSize, Offer.quote, Offer.invoke, Offer.seq, Offer.join,
    Offer.ofUsage, Usage.zero, Demand.zero, Demand.seq, Demand.join, Demand.ofGate,
    Loan.Bound.eval, Loan.Bound.eval_plus, Loan.Bound.eval_choice,
    Usage.mk.injEq, Demand.mk.injEq, and_true]
  omega

private def allowance (w : Width) : Allowance :=
  ⟨0, schedule f.work.bill args.cost 0, w⟩

private theorem paid (w : Width) (ok : ∀ s, w.eval s = min limit (f.width s))
    (e : Providers) :
    PriceBound (Packet xs).measure (.sum (.pair .word (Packet xs)) (Packet xs) : Kind).measure
      ((stream f xs key rs args limit).link e) (allowance f args w) := by
  rw [link_eq]
  refine ⟨by exact Int.le_refl _, by exact Int.le_refl _, ?_⟩
  rintro ⟨b,v⟩ space n room
  let s := (Packet xs).measure.size (b,v)
  let effective := min limit (f.width s)
  have same := stream_min_run f key rs args b v limit space (n := s) (Nat.le_refl _) (Nat.le_refl _)
  rw [same]
  have tight := PriceBound.ofShape (stream f xs key rs args effective).shape
  simp only [allowance,Allowance.growAt,Allowance.quote,Nat.zero_add,ok] at room ⊢
  obtain ⟨grow,price⟩ := tight.paid (b,v) space n (by
    simpa only [costOf,Allowance.growAt,growth_eq,Width.eval_zero,Nat.add_zero] using room)
  simpa only [costOf,Allowance.growAt,growth_eq,Width.eval_zero,Nat.add_zero,Allowance.quote,
    Offer.quote_zero,plan_eq,schedule_quote] using And.intro grow price

private def net : Loan.Bound := ((Loan.Bound.lit args.cost).plus f.work.bill).plus (.lit 3)

variable {k : Kind} (yes : Code (.pair .word (Packet xs)) k) (no : Code (Packet xs) k)

private theorem handled (w : Width) (ok : ∀ s, w.eval s = min limit (f.width s))
    (e : Providers) :
    PriceBound (Packet xs).measure k.measure
      (.seq ((stream f xs key rs args limit).link e) (.branch (yes.link e) (no.link e)))
      ((allowance f args w).retry yes.portable no.portable (net f args)) := by
  apply (paid f key rs args limit w ok e).retry (yes.priced e) (no.priced e)
  rintro ⟨b,v⟩ space n z size refused
  rw [link_eq] at refused ⊢
  simp only [net,Loan.Bound.eval_plus,Loan.Bound.eval]
  exact stream_declined f key rs args b v limit space n size refused

/-- The implementation, path facts and projection come from the ordinary
branch. Only the pricing proof uses the guaranteed refund on refusal. -/
private def handle (w : Width) (ok : ∀ s, w.eval s = min limit (f.width s)) :
    Code (Packet xs) k :=
  let body := (stream f xs key rs args limit).seq (.branch yes no)
  let u := (allowance f args w).retry yes.portable no.portable (net f args)
  let proof := handled f key rs args limit yes no w ok
  { body with
    portable := u
    priced := proof
    stepAnalysis := .summary (u := u) proof body.flow body.linked_describes }

/-- A planned width must fit the word passed to the allocator, even when
the source imposes no smaller limit. -/
def wordLimit : Nat := 2^32-1

def inferred : Except String (Code (Packet xs) k) :=
  match h : f.output.bill.line with
  | some (rate,offset) =>
    .ok (handle f key rs args wordLimit yes no (.clamp wordLimit rate offset) (by
      intro s
      rw [Width.eval_clamp, Stream.Func.width, Loan.Bound.line_sound h, Nat.mul_comm rate]))
  | none => .error s!"stream '{f.name}' needs an explicit 'upto' for a non-affine output width"

end StreamPrice
end Lorenz.Named
