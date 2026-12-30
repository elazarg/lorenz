import Lorenz.Owner
import Proofs.OwnedFrameTrace
import Proofs.FrameTargetSpec

/-!
# Recover the tagged owner and its charges from an executable frame report

The success paths transfer a fresh, exactly sized wire. In both other
cases the original owner stays with the caller. The gate reserves the
step peak even when the final failed reservation leaves a refund.
-/
namespace Lorenz.Library.FrameReceipt
open Store FrameTarget

abbrev Receipt := (Sum Buffer Buffer × Unit) × Usage

def total (n z space : Nat) :=
  (Owner.stage n).seq (OwnedFrame.charge n z (space - (n+1)))

def account (n path m draw work peak : Nat) : Usage :=
  let live := if 2 ≤ path then m+1 else n+1
  ⟨⟨draw,work⟩, ⟨peak,live⟩, ⟨2,0⟩⟩

/-- Decode the metered report. An absent report is handled separately.
Both successes put the initialized wire after the five-word header. -/
def decode (xs : List Word) : List Word → Option Receipt
  | path::m::draw::work::peak::wire =>
    let fresh := 2 ≤ path.toNat
    if path.toNat ≤ 3 ∧ wire.length = (if fresh then m.toNat else 0) then
      let out := if fresh then Sum.inl (Buffer.ofList wire) else .inr (Buffer.ofList xs)
      some ((out, ()), account xs.length path.toNat m.toNat draw.toNat work.toNat peak.toNat)
    else none
  | _ => none

theorem costs (n z space : Nat) :
    let r := plan n z space
    total n z space = account n r.path r.m r.draw (r.draw-r.refund) r.peak := by
  simp only [plan, total, Owner.stage, OwnedFrame.charge]
  repeat' split
  all_goals simp [account, Usage.seq, Demand.seq, Demand.ofGate, Demand.zero] <;> omega

/-- The path tag distinguishes a width failure (no reservation) from
two failed reservations, and a successful retry from immediate success. -/
theorem refusals (xs : List Word) (space : Nat) :
    (OwnedFrame.program.history sem observe (.ofList xs,()) (space - (xs.length+1))).countP
        (!·.clear) =
      let path := (plan xs.length (xs.count 0) space).path
      if path = 0 then 0 else 3 - path := by
  rw [OwnedFrame.refusal_count]
  simp only [plan]
  repeat' split
  all_goals simp_all <;> omega

theorem paid (n z : Nat) (b : Budget) :
    (total n z b.cells).Fits b ↔
    2 ≤ b.frames ∧ n+3 ≤ b.cells ∧ (plan n z b.cells).draw ≤ b.steps := by
  rw [costs]
  simp only [account, Usage.Fits]
  unfold plan
  dsimp only
  repeat' split
  all_goals simp <;> omega

theorem arm (xs : List Word) (space : Nat) :
    OwnedFrame.result xs (space - (xs.length + 1)) =
      if 2 ≤ (plan xs.length (xs.count 0) space).path then
        .inl (.ofList (Frames.frame xs)) else .inr (.ofList xs) := by
  unfold OwnedFrame.result
  dsimp only
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  simp only [plan]
  repeat' split
  all_goals simp only <;> omega

theorem recover (xs : List Word) (space : Nat) (small : xs.length ≤ 4096) :
    let r := plan xs.length (xs.count 0) space
    decode xs (r.words xs) =
      some ((OwnedFrame.result xs (space - (xs.length + 1)), ()), total xs.length (xs.count 0) space) := by
  rw [costs, arm]
  let r := plan xs.length (xs.count 0) space
  have count : xs.count 0 ≤ xs.length := List.count_le_length ..
  obtain ⟨path, size, _, refund, draw, peak, _⟩ := fields xs.length (xs.count 0) space small count
  have fit : r.path < 2^32 := Nat.lt_of_le_of_lt path (by decide)
  have width : r.m < 2^32 := by unfold r; omega
  have work : r.draw - r.refund < 2^32 := Nat.lt_of_le_of_lt (Nat.sub_le ..) draw
  have wire : (Frames.frame xs).length = r.m := (Frames.wire_length xs).trans size.symm
  unfold r at fit width work wire
  by_cases success : 2 ≤ (plan xs.length (xs.count 0) space).path
  all_goals simp only [Report.words, Report.header, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, decode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt width,
    Nat.mod_eq_of_lt draw, Nat.mod_eq_of_lt work, Nat.mod_eq_of_lt peak, path, true_and, success, wire,
    List.length_nil, ite_true, ite_false, eq_self]

def summary (xs : List Word) (b : Budget) : Receipt :=
  ((OwnedFrame.result xs (b.cells - (xs.length + 1)), ()), total xs.length (xs.count 0) b.cells)

theorem request_iff (xs : List Word) (b : Budget) :
    (request xs b.steps b.cells b.frames).isSome ↔ (summary xs b).2.Fits b := by
  simp only [summary, paid, request]
  split <;> simp_all only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, iff_self, true_and]

theorem decoded (xs : List Word) (b : Budget) (small : xs.length ≤ 4096) :
    (request xs b.steps b.cells b.frames).bind (decode xs) =
      if (summary xs b).2.Fits b then some (summary xs b) else none := by
  simp only [summary, paid, request]
  split
  · exact recover xs b.cells small
  · rfl

/-- Bind the report to dispatch and execution of the exported procedure.
The comparison includes staging and the full signed resource receipt. -/
theorem source (xs : List Word) (b : Budget) :
    Owner.invoke OwnedFrame.program xs () b =
      if (summary xs b).2.Fits b then some (summary xs b) else none :=
  Owner.invoke_of_run _ xs () b (OwnedFrame.run xs _)

theorem correct (xs : List Word) (b : Budget) (small : xs.length ≤ 4096) :
    (request xs b.steps b.cells b.frames).bind (decode xs) =
      Owner.invoke OwnedFrame.program xs () b :=
  (decoded xs b small).trans (source xs b).symm

theorem present (xs : List Word) (b : Budget) :
    (request xs b.steps b.cells b.frames).isSome =
      (Owner.invoke OwnedFrame.program xs () b).isSome := by
  rw [source]
  apply Bool.eq_iff_iff.mpr
  rw [request_iff]
  split <;> simp_all

end Lorenz.Library.FrameReceipt
