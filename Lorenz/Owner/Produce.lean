import Lorenz.Owner.Plan

/-! Exact usage and result of a two-pass append. The repeated pass sees
the original payload, even if reservation changed its backing capacity. -/
namespace Lorenz.Owner.Plan
open Static Store

theorem produce_eq {α : Type} (i : Account α) (b : Buffer) (v : α)
    (out : List Word × Word) (limit work space : Nat)
    (plan : Prog Op (Buffer × α) (Sum ((Buffer × Word) × α) (Buffer × α)))
    (commit : Prog Op (Pending × α) (Word × Buffer × α))
    (planned : plan.run sem (b,v) space =
      let n := out.1.length
      (if n ≤ limit ∧ n < 2^32 then .inl ((b,BitVec.ofNat 32 n),v) else .inr (b,v), .tick work))
    (again : ∀ (p : Pending), p.buf.data = b.data → ∀ s, commit.run sem (p,v) s =
      ((out.2, write p (fun j => out.1.toArray[j]?.getD 0), v), .tick work)) :
    produce b.data b.spare (i.view v) out limit (.tick work) space =
      let code : Prog Op (Buffer × α) (Sum (Word × Buffer × α) (Buffer × α)) :=
        .call (.seq plan (.branch (.seq (.first (.prim (.request limit))) (.seq .dist
          (.branch (.seq commit .inl) .inr))) .inr))
      let r := code.run sem (b,v) space
      ((sum (pair wordSize (pair bufferSize i)) (pair bufferSize i)).view r.1, r.2) := by
  have cap : b.data.length + b.spare = b.cap := Nat.add_sub_of_le b.fits
  have fits : out.1.length ≤ b.spare ↔ b.data.length + out.1.length ≤ b.cap := by omega
  have tape : (List.range out.1.length).map (fun j => out.1.toArray[j]?.getD 0) = out.1 := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    simp [List.getElem?_eq_getElem hj]
  have balance : (Usage.tick work).cells.remaining space = space := by
    simp [Usage.tick, Demand.remaining, Demand.zero]
  simp only [produce, fits, cap, Prog.run, Prog.thenRun, planned, balance]
  by_cases ok : out.1.length ≤ limit ∧ out.1.length < 2^32
  · simp only [ite_eq_left ok, Sum.elim_inl, sem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ok.2,
      Nat.min_eq_left ok.1, Buffer.reserve, Buffer.reserveUsage]
    split <;> (try split) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, again, Usage.zero_seq,
        Usage.seq_zero (Usage.valid_tick _), sum, pair, wordSize, bufferSize,
        Buffer.spare, write, tape, List.length_append, Nat.sub_sub]
    rw [Usage.seq_zero (by simp [Usage.Valid])]
  · simp only [ite_eq_right ok, Sum.elim_inr, Usage.seq_zero (Usage.valid_tick _)]
    rfl

end Lorenz.Owner.Plan
