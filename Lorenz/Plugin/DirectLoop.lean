import Lorenz.Plugin.DirectTraverse

/-!
# From a metered scan to instruction-by-instruction loop execution

One iteration has three possible exits. A successful guard jumps over
the loop, a stop in the body does the same, and a completed visit returns
to the guard by a depth-zero branch. There is no other exit. The proof
keeps the two labels active around every iteration, even a nested scan.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct
open Memory (Machine)
open Prefix (combine)

private def bill (c visit body : Cost) :=
  appendCost (appendCost c (under visit)) (under body)

/-- Running without another visit leaves the accumulator unchanged. -/
private theorem paid_exit (c : Cost) (labels : 2 ≤ c.control) :
    c = appendCost c (under Memory.zero) := by
  simp only [appendCost,under,Memory.zero,Nat.add_zero,Nat.zero_add,Nat.max_zero,
    Nat.max_eq_left labels]

private theorem paid_stop (c visit body : Cost) :
    bill c visit body = appendCost c (under (combine visit body)) := by
  simp only [bill,appendCost,under,combine,Nat.add_assoc,Nat.max_assoc,Nat.add_max_add_right]

/-- The continuation reserves the edge and the next test. The setup
already covers their peak operands and labels. -/
private theorem cover_edge (t : Traversal) (d : Cost)
    (space : t.setup.stack ≤ d.stack) (labels : 2 ≤ d.control) :
    appendCost d (under (combine (edgeFee t) (guardFee t))) =
      {d with ops := d.ops + t.back} := by
  have fee : (edgeFee t).ops + (guardFee t).ops = t.back := by cases t <;> rfl
  have stack : max (edgeFee t).stack (guardFee t).stack ≤ t.setup.stack := by
    cases t <;> simp [guardFee,testFee,edgeFee,combine,Traversal.setup]
  have control : max (edgeFee t).control (guardFee t).control + 2 = 2 := by
    cases t <;> rfl
  simp only [appendCost,under,combine,fee,control,Nat.max_eq_left (Nat.le_trans stack space),
    Nat.max_eq_left labels]

private theorem paid_back (t : Traversal) (c visit body rest : Cost) (room : t.setup.stack ≤ c.stack) :
    let d := bill c visit body
    appendCost {d with ops := d.ops + t.back} (under rest) =
      appendCost c (under (combine visit (combine body
        (combine (edgeFee t) (combine (guardFee t) rest))))) := by
  have space : t.setup.stack ≤ (bill c visit body).stack :=
    Nat.le_trans room (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  have labels : 2 ≤ (bill c visit body).control :=
    Nat.le_trans (Nat.le_add_left ..) (Nat.le_max_right ..)
  dsimp only
  rw [← cover_edge t _ space labels]
  simp only [bill,appendCost,under,combine,Nat.add_assoc,Nat.max_assoc,Nat.add_max_add_right]

private theorem nested (c : Cost) :
    labelCost [] (labelCost [] c) = {under c with ops := 2 + c.ops} := by
  simp [labelCost,under]
  omega

private theorem paid_start (t : Traversal) (rest : Cost) :
    combine (startFee t) (labelCost [] (labelCost [] (combine (guardFee t) rest))) =
      appendCost t.setup (under rest) := by
  have setup : t.setup = combine (startFee t) (labelCost [] (labelCost [] (guardFee t))) := by
    cases t <;> rfl
  rw [setup]
  simp only [nested,combine,appendCost,under,Nat.add_assoc,Nat.max_assoc,Nat.add_max_add_right]

private theorem assoc (x y z : Cost) :
    combine (combine x y) z = combine x (combine y z) := by
  simp only [combine,Nat.add_assoc,Nat.max_assoc]

variable {p : Plan} {a : Memory.Access} {t : Traversal} {cur : Nat} {body : List Op}

/-- The incoming accumulator already paid the current test. The
remaining cost stays inside the two labels until the enclosing block
catches the exit. -/
private def Iterates (p : Plan) (host : Host) (cur : Nat) (t : Traversal)
    (body : List Op) (m out : Machine) (c fee : Cost) : Prop :=
  out.stopped = false ∧ ∃ rest,
    fee = appendCost c (under rest) ∧
    Runs p.pages host [.loop (guardCode cur t ++ advance p cur t ++ body ++ edge cur t)]
      (snapshot m) [] (.jump (snapshot out) 0) (labelCost [] (combine (guardFee t) rest))

private theorem exit_now (host : Host) {m : Machine} {c : Cost} (clean : m.stopped = false)
    (labels : 2 ≤ c.control) (done : m.done t cur = true) :
    Iterates p host cur t body m m c c := by
  have jump := guard_run p.pages host m cur t
  rw [ite_eq_left done] at jump
  refine ⟨clean,Memory.zero,paid_exit c labels,?_⟩
  rw [show combine (guardFee t) Memory.zero = guardFee t by simp [combine,Memory.zero]]
  exact (((jump.jumps (advance p cur t)).jumps body).jumps (edge cur t)).loop_exit

private theorem iterate (host : Host) (op : Machine → Option Machine × Cost)
    (visit : ∀ {m out : Machine} {fee : Cost}, m.stopped = false → op m = (some out,fee) →
      Runs p.pages host body (snapshot m) [] (result out 1) fee)
    (k : Nat) {m out : Machine} {c fee : Cost}
    (clean : m.stopped = false) (room : t.setup.stack ≤ c.stack) (labels : 2 ≤ c.control)
    (ok : Memory.loopMeter p a t cur op k m c = (some out,fee)) :
    Iterates p host cur t body m out c fee := by
  induction k generalizing m c with
  | zero =>
    rw [Memory.loopMeter] at ok
    split at ok
    · cases ok
      exact exit_now host clean labels ‹_›
    · cases ok
  | succ k ih =>
    rw [Memory.loopMeter] at ok
    by_cases done : m.done t cur = true
    · rw [ite_eq_left done] at ok
      cases ok
      exact exit_now host clean labels done
    rw [ite_eq_right done] at ok
    cases step : m.advance p a t cur with
    | none => simp [step] at ok
    | some z =>
      rcases z with ⟨u,d⟩
      obtain ⟨work,rfl,live,load⟩ := advance_run host step
      have test := guard_run p.pages host m cur t
      rw [ite_eq_right done] at test
      cases call : op u with
      | mk r charge =>
        cases r with
        | none => simp [step,call] at ok
        | some v =>
          have bind := visit (live.trans clean) call
          have active := (test.seq load).seq bind
          cases stop : v.stopped with
          | true =>
            simp only [step,call,stop,ite_true] at ok
            cases ok
            rw [result,ite_eq_left stop] at active
            refine ⟨rfl,combine work charge,paid_stop c work charge,?_⟩
            rw [← assoc]
            exact (active.jumps (edge cur t)).loop_exit
          | false =>
            simp only [step,call,stop,Bool.false_eq_true,ite_false] at ok
            rw [result,ite_eq_right (by simp [stop])] at active
            let d := bill c work charge
            have space : t.setup.stack ≤ d.stack ∧ 2 ≤ d.control := by
              simp only [d,bill,appendCost]
              omega
            have moving : (v.next t cur).stopped = false := by cases t <;> exact stop
            obtain ⟨live,rest,paid,later⟩ := ih (m := v.next t cur)
              (c := {d with ops := d.ops + t.back}) moving space.1 space.2 ok
            refine ⟨live,combine work (combine charge (combine (edgeFee t)
              (combine (guardFee t) rest))),paid.trans (paid_back t c work charge rest room),?_⟩
            have positive : 1 ≤ (edgeFee t).ops := by cases t <;> simp [edgeFee]
            have back := (active.seq (edge_run p.pages host v cur t)).again later
              (by simp only [combine]; omega)
            simp only [assoc] at back ⊢
            exact back

/-- Whole scan, including initialization and both labels. A break
does not visit the increment, back edge or any following guard. -/
theorem scan_run (host : Host) (safe : separate cur t = true)
    (op : Machine → Option Machine × Cost)
    (visit : ∀ {m out : Machine} {fee : Cost}, m.stopped = false → op m = (some out,fee) →
      Runs p.pages host body (snapshot m) [] (result out 1) fee)
    (k : Nat) {m out : Machine} {fee : Cost} (clean : m.stopped = false)
    (ok : Memory.loopMeter p a t cur op k (m.startLoop t cur) t.setup = (some out,fee)) :
    out.stopped = false ∧
      Runs p.pages host (scan p cur t body) (snapshot m) [] (.next (snapshot out) []) fee := by
  have entering : (m.startLoop t cur).stopped = false := by cases t <;> exact clean
  have labels : 2 ≤ t.setup.control := by cases t <;> exact Nat.le_refl _
  obtain ⟨live,rest,paid,loop⟩ :=
    iterate host op visit k entering (Nat.le_refl _) labels ok
  refine ⟨live,?_⟩
  rw [paid,← paid_start]
  exact (start_run p.pages host m safe).seq loop.block_exit

end Lorenz.Plugin.DirectBody
