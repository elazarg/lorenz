import Lorenz.Stream.Preserve

/-!
# Work for a private countdown

One tick enters the scan. Each active visit pays one tick for the advance
and one for the countdown. Reaching zero before the static limit can incur
one more such pair of ticks, but never another execution of the body.
-/
namespace Lorenz.Stream

/-- Use any uniform bound on the body, including one specialized to these
readers. An early break or an already stopped frame may spend less. -/
theorem countdown_work_of {key : String} {b : Block} (kept : b.preserves key = true)
    (fuel : Nat) (rs : Readers) (f : Frame) (s : Nat) {work : Nat}
    (body : ∀ t k, ((b.code rs).run sem t k).2.Le (.tick work)) :
    let r := ((Block.scan (.times fuel) (.seq (.step (.countDown key)) b)).code rs).run sem f s
    let n := (f.env key).toNat
    r.2.Le (.tick (1 + (min n fuel * (2 + work) + if n < fuel then 2 else 0))) := by
  let visit : Code := .seq (.prim (.step (.advance (.times fuel))))
    (.seq (.prim (.step (.countDown key))) (guardRunning true (b.code rs)))
  let loop := (guardRunning true visit).run sem
  have go (t : Frame) (k j : Nat) :
      let n := (t.env key).toNat
      (Prog.iter loop j t k).2.Le (.tick (min n j * (2 + work) + if n < j then 2 else 0)) := by
    induction j generalizing t k with
    | zero =>
      simp only [Nat.min_zero, Nat.zero_mul, Nat.not_lt_zero, ite_false]
      exact .refl _
    | succ j ih =>
      cases live : t.stopped with
      | true =>
        rw [show Prog.iter loop (j+1) t k = _ from iter_stopped rfl live visit _ _]
        exact Usage.tick_mono (Nat.zero_le _)
      | false =>
        have advance : (Scan.times fuel).advance t = t := by
          unfold Scan.advance
          split <;> rfl
        by_cases empty : t.env key = 0
        · have eq : loop t k = ({ t with stopped := true }, .tick 2) := by
            simp [loop, guardRunning_run, live, visit, Prog.run, Prog.thenRun, sem, Act.apply,
              Act.cost, Scan.stepCost, advance, empty]
          simp only [Prog.iter, Prog.thenRun, eq]
          rw [show Prog.iter loop j { t with stopped := true } _ = _ from
            iter_stopped rfl rfl visit _ _]
          simp [empty, Usage.Le.refl]
        let u := t.write key (t.env key - 1)
        have eq : loop t k =
            (((b.code rs).run sem u k).1, (Usage.tick 2).seq ((b.code rs).run sem u k).2) := by
          simp only [loop, guardRunning_run, live, Bool.and_false, Bool.false_eq_true, ite_false,
            visit, Prog.run, Prog.thenRun, sem, Act.apply, Act.cost, Scan.stepCost, advance, empty,
            Fold.stopped_write, ← Usage.seq_assoc, Usage.tick_seq]
          rfl
        have charge : (loop t k).2.Le (.tick (2 + work)) := by
          rw [eq, ← Usage.tick_seq]
          exact Usage.seq_mono (.refl _) (body u k)
        have pos : 1 ≤ (t.env key).toNat := Nat.pos_of_ne_zero fun h =>
          empty (BitVec.eq_of_toNat_eq h)
        have dec : ((loop t k).1.env key).toNat = (t.env key).toNat - 1 := by
          rw [eq]
          simp only [Fold.exec_eq, b.env_eq key rs u kept, u, Frame.env_write, ite_true]
          rw [BitVec.toNat_sub_of_le (show (1 : Scalar.Word) ≤ t.env key from BitVec.le_def.mpr pos)]
          rfl
        have all := Usage.seq_mono charge (ih (loop t k).1 ((loop t k).2.cells.remaining k))
        simp only [Usage.tick_seq, dec] at all
        refine all.trans (Usage.tick_mono ?_)
        have visits : min (t.env key).toNat (j+1) = min ((t.env key).toNat - 1) j + 1 := by omega
        rw [visits, Nat.succ_mul]
        split <;> split <;> omega
  have bill := Usage.seq_mono (Usage.Le.refl (.tick 1))
    (Usage.seq_mono (go {f with cursors := ([],[]) :: f.cursors} s fuel) (Usage.Le.refl (.tick 0)))
  rw [Usage.tick_seq, Nat.add_zero, Usage.tick_seq] at bill
  exact bill

/-- A static quote may always include the two-tick zero probe. -/
theorem countdown_work {key : String} {b : Block} (kept : b.preserves key = true)
    (fuel : Nat) (rs : Readers) (f : Frame) (s n : Nat)
    (size : ∀ xs ∈ rs, xs.length ≤ n) :
    let r := ((Block.scan (.times fuel) (.seq (.step (.countDown key)) b)).code rs).run sem f s
    r.2.Le (.tick (1 + (min (f.env key).toNat fuel * (2 + (b.bound true).eval n) + 2))) := by
  have h := countdown_work_of kept fuel rs f s (fun t k => (b.valid rs n size t k).1)
  refine h.trans (Usage.tick_mono ?_)
  split <;> omega

end Lorenz.Stream
