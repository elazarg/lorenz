import Proofs.AllowanceSlotsVisit
import Proofs.AllowanceSlotsCorrect
import Proofs.AllowanceRowsGroup

/-! The two running totals and the scan for all remaining payees
implement the same grouping contract as the original provider. -/
namespace Lorenz.Library.Allowance.Slots
open Lorenz.Stream Lorenz.Stream.Fold Scalar

namespace Group

private def scan := Rows.scan 15 0 keys (some "i") visit

private def pay : Block :=
  let init := Block.seq (.seq (.seq .skip (.step (.assign "left" (.var "control"))))
    (.step (.assign "a" (.lit 0)))) (.step (.assign "b" (.lit 0)))
  .seq (.seq init scan) (.step (.assign "$result" (.bin .eq (.var "left") (.lit 0))))

private theorem body : producerBody = Rows.protect ["batch"] [(0,keys)] pay := by kernel_rfl

private theorem hidden (s : Frame) (x : Word) (v : State) (h : Holds s.env s.sink v) :
    Holds (s.write "$row15" x).env s.sink v := by
  simpa [Holds,Frame.env_write] using h

private abbrev start (batch : List Word) (control : Word) :=
  Frame.start ["batch"] ["control"] [batch] [control]

private abbrev ready (batch : List Word) (control : Word) :=
  (((start batch control).write "left" control).write "a" 0).write "b" 0

private theorem execute (batch : List Word) (control : Word) :
    exec [batch] pay (start batch control) =
      let t := exec [batch] scan (ready batch control)
      t.write "$result" (flag (t.env "left" == 0)) := by
  have live : scan.exits = false := rfl
  simp only [pay,exec_seq,exec_skip,exec_step,Block.exits,live,Act.apply,Expr.eval,Expr.run,
    Bin.eval,Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false]
  rfl

theorem run (p : Func) (readers : p.readers = ["batch"]) (params : p.params = ["control"])
    (program : p.body = producerBody) (batch : List Word) (control : Word)
    (fit : batch.length < 2^32) :
    let r := p.run [batch] [control]
    (if r.2 != 0 then some r.1 else none) = group batch control := by
  have sized : Rows.Sized ["batch"] [(0,keys)] [batch] (start batch control) := by
    intro row member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨?_,by decide⟩
    change (BitVec.ofNat 32 batch.length).toNat = batch.length
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have check : Rows.aligned [batch] [(0,keys)] = (batch.length % 2 == 0) := by
    change ((batch.length % 2 == 0) && true) = _
    simp
  unfold Func.run Func.pass Func.start
  rw [exec_eq,readers,params,program,body,Rows.protect_exec sized (by decide),check]
  have rows := Records.Group.shape batch batch
  split at rows
  · rename_i aligned
    obtain ⟨xs,packed⟩ := rows
    rw [ite_eq_left (beq_iff_eq.mpr aligned),execute]
    let s := ready batch control
    let t := exec [batch] scan s
    have init : Holds s.env s.sink (initial control) := ⟨rfl,rfl,rfl,rfl,rfl⟩
    have inv : Holds t.env t.sink (foldRows (step batch) 0 (initial control) xs) :=
      (scannedRows (outer batch fit packed) 15 0 xs packed fit (by decide) (fun _ => rfl)
        (by decide +kernel) hidden s rfl init).1
    change (if flag (t.env "left" == 0) != 0 then some t.sink.data.reverse else none) = _
    rw [inv.1,inv.2.2.2.2,← correct batch control xs packed fit]
    simp [settle,flag]
  · rename_i odd
    rw [ite_eq_right (mt beq_iff_eq.mp odd)]
    exact (rows 0 control).symm

end Group

/-- The provider offers exactly the specified triples. A malformed row,
a bad payment or a mismatched control makes the entire offer fail. -/
theorem group_offer (e : Plugin.Entry) (h : e.provider = producer)
    (batch : List Word) (control : Word) (fit : batch.length < 2^32) :
    e.offer [batch] [control] = group batch control := by
  rw [Plugin.Entry.offer,h]
  exact Group.run producer producer_eq.1 producer_eq.2.1 producer_eq.2.2 batch control fit

end Lorenz.Library.Allowance.Slots
