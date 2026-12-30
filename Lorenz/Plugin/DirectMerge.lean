import Lorenz.Plugin.DirectOps

/-!
# Choosing the next word in a merge

The first conditional tests the left cursor. With a left head, a second
test decides whether to load and compare the right head. Without a left
head the program goes straight to the right load. Each successful path
then moves exactly the selected head into the visible binding and advances
that cursor. The two tests have i32 results. The final conditional is void.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct
open Memory (Machine)
open Prefix (combine)

private def inspect (c : Cost) : Cost := (⟨3,2,0⟩ : Cost).enter c

private def withLeft (c : Cost) : Cost := inspect (combine ⟨5,2,0⟩ (inspect c))

private theorem both_paid (c : Cost) :
    mergeFee c = under ((withLeft (combine ⟨5,2,0⟩ c)).enter ⟨6,2,0⟩) := by
  simp only [mergeFee,under,withLeft,inspect,combine,Cost.enter,Cost.mk.injEq]
  omega

private theorem literal (pages : Nat) (host : Host) (m : Machine) (v : Word) :
    Runs pages host [.const v] (snapshot m) [] (.next (snapshot m) [v]) ⟨1,1,0⟩ :=
  Runs.single (Nat.le_refl 1) fun _ _ => rfl

variable {pages : Nat} {host : Host} {p : Plan} {access : Memory.Access}
  {m u : Machine} {v : Word} {fee : Cost} {cur a b x y item : Nat} {prefer : Expr}

private theorem available_run {yes no : List Op} {r : Nat}
    (h : Runs pages host (if (m.env cur).toNat < (m.env (lenSlot r)).toNat then yes else no)
      (snapshot m) [] (.next (snapshot u) [v]) fee) :
    Runs pages host (available cur r yes no) (snapshot m) []
      (.next (snapshot u) [v]) (inspect fee) := by
  have test : Prefix.run [.get cur,.get (lenSlot r),.bin .lt] m.env [] =
      some (.next m.env [truth ((m.env cur).toNat < (m.env (lenSlot r)).toNat)],⟨3,2,0⟩) := rfl
  rw [inspect,← enter_cost]
  refine (lift_run pages host test m.mem).seq (Runs.cond_value ?_)
  by_cases lt : (m.env cur).toNat < (m.env (lenSlot r)).toNat
  · rw [ite_eq_left lt] at h
    rw [decide_eq_true lt,ite_eq_right (show truth true ≠ 0 by decide)]
    exact h
  · rw [ite_eq_right lt] at h
    rw [decide_eq_false lt,ite_eq_left (show truth false = 0 from rfl)]
    exact h

private theorem take_run (pages : Nat) (host : Host) (m : Machine) (cur item : Nat) :
    Runs pages host (takeHead cur item) (snapshot m) []
      (.next (snapshot ((m.set item (m.env (cur+2))).inc cur)) []) ⟨6,2,0⟩ :=
  (copy_run pages host m (cur+2) item).seq (inc_run pages host _ cur)

private def chosen (cur item : Nat) (u : Machine) (v : Word) : Machine :=
  if v = 0 then (u.set item (u.env (cur+3))).inc (cur+1)
  else (u.set item (u.env (cur+2))).inc cur

private theorem take (item : Nat)
    (pick : Runs p.pages host (pickHead p cur a b x y prefer) (snapshot m) []
      (.next (snapshot u) [v]) fee) :
    Runs p.pages host (merge p cur a b x y prefer item) (snapshot m) []
      (.next (snapshot (chosen cur item u v)) []) (fee.enter ⟨6,2,0⟩) := by
  refine cond_run pick ?_
  by_cases zero : v = 0
  · rw [ite_eq_left zero,chosen,ite_eq_left zero]
    exact take_run _ _ _ _ _
  · rw [ite_eq_right zero,chosen,ite_eq_right zero]
    exact take_run _ _ _ _ _

private theorem left_pick {w : Word}
    (lt : (m.env cur).toNat < (m.env (lenSlot a)).toNat)
    (read : m.load p access a cur = some w)
    (inner : let l := m.set (cur+2) w
      Runs p.pages host
        (if (l.env (cur+1)).toNat < (l.env (lenSlot b)).toNat then
          load p (cur+1) b (cur+3) ++ lift (Prefix.expr (heads cur x y prefer))
        else [.const 1]) (snapshot l) [] (.next (snapshot u) [v]) fee) :
    Runs p.pages host (pickHead p cur a b x y prefer) (snapshot m) []
      (.next (snapshot u) [v]) (withLeft fee) := by
  unfold pickHead withLeft
  refine available_run ?_
  rw [ite_eq_left lt]
  exact (load_run host read (cur+2)).seq (available_run inner)

theorem merge_run (host : Host)
    (ok : m.advance p access (.merge a b x y prefer item) cur = some (u,fee)) :
    ∃ c, fee = under c ∧ u.stopped = m.stopped ∧
      Runs p.pages host (merge p cur a b x y prefer item) (snapshot m) []
        (.next (snapshot u) []) c := by
  rw [Memory.Machine.advance] at ok
  by_cases left : (m.env cur).toNat < (m.env (lenSlot a)).toNat
  case neg =>
    simp only [ite_eq_right left,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨w,read,rfl,rfl⟩ := ok
    let r := m.set (cur+3) w
    have pick : Runs p.pages host (pickHead p cur a b x y prefer) (snapshot m) []
        (.next (snapshot r) [0]) (inspect ⟨6,2,0⟩) := by
      unfold pickHead
      refine available_run ?_
      rw [ite_eq_right left]
      exact (load_run host read (cur+3)).seq (literal p.pages host r 0)
    exact ⟨⟨17,2,1⟩,rfl,rfl,take item pick⟩
  rw [ite_eq_left left] at ok
  cases read : m.load p access a cur with
  | none => rw [read] at ok; contradiction
  | some w =>
    let l := m.set (cur+2) w
    simp only [read,bind,Option.bind_some] at ok
    by_cases right : (l.env (cur+1)).toNat < (l.env (lenSlot b)).toNat
    case neg =>
      rw [ite_eq_right right] at ok
      cases ok
      have pick : Runs p.pages host (pickHead p cur a b x y prefer) (snapshot m) []
          (.next (snapshot l) [1]) (withLeft ⟨1,1,0⟩) := by
        refine left_pick left read ?_
        dsimp only
        rw [ite_eq_right right]
        exact literal p.pages host l 1
      exact ⟨⟨21,2,2⟩,rfl,rfl,take item pick⟩
    rw [ite_eq_left right] at ok
    cases second : l.load p access b (cur+1) with
    | none => rw [second] at ok; contradiction
    | some z =>
      let n := l.set (cur+3) z
      let e := heads cur x y prefer
      rw [second] at ok
      simp only [Option.bind_some] at ok
      cases eval : e.eval n.env with
      | none => rw [eval] at ok; contradiction
      | some d =>
        rw [eval] at ok
        cases ok
        have pick : Runs p.pages host (pickHead p cur a b x y prefer) (snapshot m) []
            (.next (snapshot n) [d]) (withLeft (combine ⟨5,2,0⟩ (e.spent n.env))) := by
          refine left_pick left read ?_
          dsimp only
          rw [ite_eq_left right]
          exact (load_run host second (cur+3)).seq
            (value_run (m := n) p.pages host eval)
        refine ⟨_,both_paid _,?_,take item pick⟩
        split <;> rfl

end Lorenz.Plugin.DirectBody
