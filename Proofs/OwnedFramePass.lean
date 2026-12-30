import Proofs.OwnedFrameModel

/-! Charge the actual encoder body once for each planning or commit pass.
The data proof is shared with the framed stream clients. -/
namespace Lorenz.Library.OwnedFrame
open Lorenz.Stream Scalar

private def visit (rs : Readers) : Code :=
  let bump := Block.step (.assign "frame.raw" (.bin .add (.var "frame.raw") (.lit 1)))
  let test := Test.cond (.bin .eq (.var "x") (.lit 0))
  let stuff := Block.branch test (.seq .skip (.step (.emit (.lit 0)))) .skip
  let body := Block.seq (.seq (.seq .skip bump) stuff) (.step (.emit (.var "x")))
  .seq (.prim (.step (.advance (.each 0 "x")))) (body.code rs)

private def start (xs : List Word) :=
  { (Frames.encoder.provider.start [xs] []).write "frame.raw" 0 with cursors := [(xs,[])] }

private theorem checked : ∀ (xs : List Word),
    (Frames.encoder.provider.pass [xs] []).2 =
    let scan := Prog.iter ((visit [xs]).run sem) xs.length (start xs) 0
    let prefixCost := (Usage.tick 2).seq ((Usage.tick 1).seq (scan.2.seq .zero))
    ((prefixCost.seq (.tick 2)).seq (.tick 2)).seq (.tick 2) := by kernel_rfl

private theorem spent (rs : Readers) (xs : List Word) (f : Frame) (s : Nat)
    (cursor : f.cursors = [(xs,[])]) :
    (Prog.iter ((visit rs).run sem) xs.length f s).2 =
      Usage.tick (8*xs.length + 2*xs.count 0) := by
  induction xs generalizing f s with
  | nil => rfl
  | cons x xs ih =>
    let t := (visit rs).run sem f s
    have next : t.1.cursors = [(xs,[])] ∧
        t.2 = Usage.tick (if x = 0#32 then 10 else 8) := by
      by_cases h : x = 0#32 <;>
        simp [t,visit,Block.code,Block.exits,guardRunning,Prog.run,Prog.thenRun,sem,
          Act.apply,Scan.advance,cursor,Test.choose,Expr.eval,Expr.run, Bin.eval,flag,Frame.env_write,
          h] <;> first | rfl | exact ⟨rfl, rfl⟩
    rw [List.length_cons, Prog.iter, Prog.thenRun]
    change t.2.seq _ = _
    rw [ih _ _ next.1, next.2, Usage.tick_seq]
    congr 1
    by_cases h : x = 0#32 <;> simp [h] <;> omega

theorem pass_price (xs : List Word) :
    (Frames.encoder.provider.pass [xs] []).2 = Usage.tick (9 + 8*xs.length + 2*xs.count 0) := by
  rw [checked]
  simp only [spent [xs] xs (start xs) 0 rfl, Usage.seq_zero (Usage.valid_tick _), Usage.tick_seq]
  congr 1
  omega

end Lorenz.Library.OwnedFrame
