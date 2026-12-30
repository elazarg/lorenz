import Lorenz.Plugin.DirectOps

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

/-- Inside a scan the block and loop labels are already live. -/
def under (c : Cost) : Cost := {c with control := c.control + 2}

/-- Both a forward reader and a fixed repetition have the same control
instructions. The work performed before the body differs. -/
structure Forward (p : Plan) (a : Memory.Access) (host : Host) (t : Traversal)
    (cur : Nat) (limit : Expr) (advance : List Op) : Prop where
  setup : t.setup = ⟨8,2,2⟩
  back : t.back = 9
  start (m : Machine) : m.startLoop t cur = m.set cur 0
  next (m : Machine) : m.next t cur = m.inc cur
  test (m : Machine) :
    Runs p.pages host (guardCode cur limit) (snapshot m) []
      (if m.done t cur then .jump (snapshot m) 1 else .next (snapshot m) []) ⟨4,2,0⟩
  visit {m u : Machine} {fee : Cost} : m.advance p a t cur = some (u,fee) →
    ∃ c, fee = under c ∧ u.stopped = m.stopped ∧
      Runs p.pages host advance (snapshot m) [] (.next (snapshot u) []) c

theorem Forward.each (p : Plan) (a : Memory.Access) (host : Host) (cur r i : Nat) :
    Forward p a host (.each r i) cur (.get (lenSlot r)) (load p cur r i) := by
  refine ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun m => ?_,?_⟩
  · exact guard_run p.pages host m cur _ _ rfl rfl
  · intro m u fee ok
    simp only [Memory.Machine.advance,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨v,h,rfl,rfl⟩ := ok
    exact ⟨⟨5,2,0⟩,rfl,rfl,load_run host h i⟩

theorem Forward.times (p : Plan) (a : Memory.Access) (host : Host) (cur n : Nat) :
    Forward p a host (.times n) cur (.const (BitVec.ofNat 32 n)) [] := by
  refine ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun m => ?_,?_⟩
  · exact guard_run p.pages host m cur _ _ rfl rfl
  · intro m u fee ok
    cases ok
    exact ⟨⟨0,0,0⟩,rfl,rfl,Runs.nil _ _ _ _⟩

private def bill (c visit body : Cost) :=
  appendCost (appendCost c (under visit)) (under body)

/-- Running without another visit leaves the accumulator unchanged. -/
private theorem paid_exit (c : Cost) (labels : 2 ≤ c.control) :
    c = appendCost c (under Memory.zero) := by
  simp only [appendCost,under,Memory.zero,Nat.add_zero,Nat.zero_add,Nat.max_zero,
    Nat.max_eq_left labels]

private theorem paid_stop (c visit body : Cost) :
    bill c visit body = appendCost c (under (combine visit body)) := by
  simp only [bill,appendCost,under,combine,Cost.mk.injEq]
  omega

/-- The continuation reserves four increment instructions, one branch,
and the next four-instruction guard. Their peaks are already covered. -/
private theorem paid_back (c visit body rest : Cost) (room : 2 ≤ c.stack) :
    let d := bill c visit body
    appendCost {d with ops := d.ops + 9} (under rest) =
      appendCost c (under (combine visit (combine body
        (combine ⟨5,2,0⟩ (combine ⟨4,2,0⟩ rest))))) := by
  simp only [bill,appendCost,under,combine,Cost.mk.injEq]
  omega

private theorem paid_start (rest : Cost) :
    combine ⟨2,1,0⟩ (labelCost [] (labelCost [] (combine ⟨4,2,0⟩ rest))) =
      appendCost ⟨8,2,2⟩ (under rest) := by
  simp only [combine,labelCost,appendCost,under,Cost.mk.injEq,List.length_nil]
  omega

private theorem assoc (x y z : Cost) :
    combine (combine x y) z = combine x (combine y z) := by
  simp only [combine,Nat.add_assoc,Nat.max_assoc]

variable {p : Plan} {a : Memory.Access} {host : Host} {t : Traversal}
  {cur : Nat} {limit : Expr} {advance body : List Op}

/-- The incoming accumulator already paid the current test. The
remaining cost stays inside the two labels until the enclosing block
catches the exit. -/
private def Iterates (pages : Nat) (host : Host) (cur : Nat) (limit : Expr)
    (advance body : List Op) (m out : Machine) (c fee : Cost) : Prop :=
  out.stopped = false ∧ ∃ rest,
    fee = appendCost c (under rest) ∧
    Runs pages host [.loop (guardCode cur limit ++ advance ++ body ++ inc cur ++ [.br 0])]
      (snapshot m) [] (.jump (snapshot out) 0) (labelCost [] (combine ⟨4,2,0⟩ rest))

private theorem exit_now (f : Forward p a host t cur limit advance)
    {m : Machine} {c : Cost} (clean : m.stopped = false)
    (labels : 2 ≤ c.control) (done : m.done t cur = true) :
    Iterates p.pages host cur limit advance body m m c c := by
  have jump := f.test m
  rw [ite_eq_left done] at jump
  exact ⟨clean,Memory.zero,paid_exit c labels,
    ((((jump.jumps advance).jumps body).jumps (inc cur)).jumps [.br 0]).loop_exit⟩

private theorem iterate (f : Forward p a host t cur limit advance)
    (op : Machine → Option Machine × Cost)
    (visit : ∀ {m out : Machine} {fee : Cost}, m.stopped = false → op m = (some out,fee) →
      Runs p.pages host body (snapshot m) [] (result out 1) fee)
    (k : Nat) {m out : Machine} {c fee : Cost}
    (clean : m.stopped = false) (room : 2 ≤ c.stack) (labels : 2 ≤ c.control)
    (ok : Memory.loopMeter p a t cur op k m c = (some out,fee)) :
    Iterates p.pages host cur limit advance body m out c fee := by
  induction k generalizing m c with
  | zero =>
    rw [Memory.loopMeter] at ok
    split at ok
    · cases ok
      exact exit_now f clean labels ‹_›
    · cases ok
  | succ k ih =>
    rw [Memory.loopMeter] at ok
    by_cases done : m.done t cur = true
    · rw [ite_eq_left done] at ok
      cases ok
      exact exit_now f clean labels done
    rw [ite_eq_right done] at ok
    cases step : m.advance p a t cur with
    | none => simp [step] at ok
    | some z =>
      rcases z with ⟨u,d⟩
      obtain ⟨work,rfl,live,load⟩ := f.visit step
      have test := f.test m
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
            exact ((active.jumps (inc cur)).jumps [.br 0]).loop_exit
          | false =>
            simp only [step,call,stop,Bool.false_eq_true,ite_false,f.next,f.back] at ok
            rw [result,ite_eq_right (by simp [stop])] at active
            let d := bill c work charge
            have space : 2 ≤ d.stack ∧ 2 ≤ d.control := by
              simp only [d,bill,appendCost]
              omega
            obtain ⟨live,rest,paid,later⟩ :=
              ih (m := v.inc cur) (c := {d with ops := d.ops + 9}) stop space.1 space.2 ok
            refine ⟨live,combine work (combine charge (combine ⟨5,2,0⟩
              (combine ⟨4,2,0⟩ rest))),paid.trans (paid_back c work charge rest room),?_⟩
            have edge : Runs p.pages host (inc cur ++ [.br 0]) (snapshot v) []
                (.jump (snapshot (v.inc cur)) 0) ⟨5,2,0⟩ :=
              (inc_run p.pages host v cur).seq (Runs.br p.pages host (snapshot (v.inc cur)) 0)
            rw [List.append_assoc _ (inc cur)] at later
            have back := (active.seq edge).again later (by simp only [combine]; omega)
            simp only [assoc,List.append_assoc] at back ⊢
            exact back

/-- Whole scan, including initialization and both labels. A break
does not visit the increment, back edge or any following guard. -/
theorem Forward.scan_run (f : Forward p a host t cur limit advance)
    (op : Machine → Option Machine × Cost)
    (visit : ∀ {m out : Machine} {fee : Cost}, m.stopped = false → op m = (some out,fee) →
      Runs p.pages host body (snapshot m) [] (result out 1) fee)
    (k : Nat) {m out : Machine} {fee : Cost} (clean : m.stopped = false)
    (ok : Memory.loopMeter p a t cur op k (m.startLoop t cur) t.setup = (some out,fee)) :
    out.stopped = false ∧
      Runs p.pages host (scan cur limit advance body) (snapshot m) [] (.next (snapshot out) []) fee := by
  rw [f.start,f.setup] at ok
  obtain ⟨live,rest,paid,loop⟩ := iterate f op visit k (m := m.set cur 0) (c := ⟨8,2,2⟩)
    clean (Nat.le_refl _) (Nat.le_refl _) ok
  refine ⟨live,?_⟩
  rw [paid,← paid_start]
  exact (clear_run p.pages host m cur).seq loop.block_exit

end Lorenz.Plugin.DirectBody
