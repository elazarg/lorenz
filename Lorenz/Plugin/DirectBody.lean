import Lorenz.Plugin.DirectLoop

/-!
# Instruction semantics of a metered direct pass

Successful execution of the structured pass gives a run of the
corresponding instruction list. It agrees on all locals, all words of
memory and the three measured costs. Stop flags correspond to branches
until the first matching scan catches them.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct
open Memory (Machine)

variable {p : Plan} {a : Memory.Access} {m out : Machine} {fee : Cost}

theorem execute_run (host : Host) {b : Code} {cur : Nat} (exit : Nat)
    (good : safeCursors b cur = true) (clean : m.stopped = false)
    (ok : Memory.executeMeter p a b cur m = (some out,fee)) :
    (out.stopped = true → b.exits = true) ∧
    Runs p.pages host (instructions p b cur exit) (snapshot m) [] (result out exit) fee := by
  induction b generalizing cur exit m out fee with
  | skip =>
    cases ok
    simp only [result,clean,Bool.false_eq_true,ite_false,false_implies,true_and]
    exact Runs.nil _ _ _ _
  | stop =>
    cases ok
    exact ⟨fun _ => rfl,Runs.br p.pages host (snapshot m) exit⟩
  | set i e =>
    simp only [Memory.executeMeter,Memory.execute,Prod.mk.injEq,Option.map_eq_some_iff] at ok
    obtain ⟨⟨v,h,rfl⟩,rfl⟩ := ok
    have live : (m.set i v).stopped = false := clean
    simp only [result,live,Bool.false_eq_true,ite_false,false_implies,true_and]
    exact set_run _ _ h i
  | emit e =>
    simp only [Memory.executeMeter,Memory.execute,Prod.mk.injEq,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,h,write⟩,rfl⟩ := ok
    obtain ⟨run,live⟩ := emit_run host h write
    simp only [result,live,clean,Bool.false_eq_true,ite_false,false_implies,true_and]
    exact run
  | finish e =>
    simp only [Memory.executeMeter,Memory.execute,Prod.mk.injEq,Option.map_eq_some_iff] at ok
    obtain ⟨⟨v,h,rfl⟩,rfl⟩ := ok
    obtain ⟨run,live⟩ := finish_run p.pages host p h
    simp only [result,live,clean,Bool.false_eq_true,ite_false,false_implies,true_and]
    exact run
  | update index old value hit =>
    rw [Memory.executeMeter] at ok
    obtain ⟨run,live⟩ := update_run host ok
    simp only [result,live,clean,Bool.false_eq_true,ite_false,false_implies,true_and]
    exact run
  | seq x y hx hy =>
    simp only [safeCursors,Bool.and_eq_true] at good
    rw [Memory.executeMeter] at ok
    cases first : Memory.executeMeter p a x cur m with
    | mk r left =>
      cases r with
      | none => simp [Memory.chain,first] at ok
      | some t =>
        obtain ⟨stops,run⟩ := hx exit good.1 clean first
        cases stopped : t.stopped with
        | true =>
          simp only [Memory.chain,first,stopped,ite_true] at ok
          cases ok
          refine ⟨fun _ => by simp [Code.exits,stops stopped],?_⟩
          rw [result,ite_eq_left stopped] at run ⊢
          exact run.jumps _
        | false =>
          cases second : Memory.executeMeter p a y cur t with
          | mk r right =>
            simp only [Memory.chain,first,stopped,Bool.false_eq_true,ite_false,second,
              Prod.mk.injEq] at ok
            obtain ⟨rfl,rfl⟩ := ok
            obtain ⟨stops',next⟩ := hy exit good.2 stopped second
            rw [result,ite_eq_right (by simp [stopped])] at run
            exact ⟨fun h => by simp [Code.exits,stops' h],run.seq next⟩
  | branch e x y hx hy =>
    simp only [safeCursors,Bool.and_eq_true] at good
    rw [Memory.executeMeter] at ok
    cases test : e.eval m.env with
    | none => simp [test] at ok
    | some v =>
      cases branch : (if v = 0 then Memory.executeMeter p a y cur m
          else Memory.executeMeter p a x cur m) with
      | mk r charge =>
        simp only [test,branch,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rw [instructions]
        by_cases zero : v = 0
        · rw [ite_eq_left zero] at branch
          obtain ⟨stops,arm⟩ := hy (exit+1) good.2 clean branch
          refine ⟨fun h => by simp [Code.exits,stops h],branch_run test ?_⟩
          rw [ite_eq_left zero]
          exact arm
        · rw [ite_eq_right zero] at branch
          obtain ⟨stops,arm⟩ := hx (exit+1) good.1 clean branch
          refine ⟨fun h => by simp [Code.exits,stops h],branch_run test ?_⟩
          rw [ite_eq_right zero]
          exact arm
  | probe r i e y n hy hn =>
    simp only [safeCursors,Bool.and_eq_true] at good
    rw [Memory.executeMeter] at ok
    cases test : e.eval m.env with
    | none => simp [test] at ok
    | some k =>
      let t := m.set cur k
      have guard := probe_guard_run (m := m) p.pages host cur r test
      dsimp only at guard
      -- Select the branch before reducing its load. Normalizing both
      -- arms here unfolds the page-size multiplication in the kernel.
      rw [test] at ok
      by_cases inside : k.toNat < (t.env (lenSlot r)).toNat
      · have selected := (ite_eq_left inside).symm.trans ok
        cases read : t.load p a r cur with
        | none => rw [read] at selected; cases selected
        | some v =>
          cases branch : Memory.executeMeter p a y cur (t.set i v) with
          | mk res cost =>
            rw [read] at selected
            simp only [branch,t,Prod.mk.injEq] at selected
            obtain ⟨rfl,rfl⟩ := selected
            obtain ⟨stops,arm⟩ := hy (m := t.set i v) (exit+1) good.1 clean branch
            rw [decide_eq_true inside] at guard
            rw [instructions]
            refine ⟨fun h => by simp [Code.exits,stops h],choose_run guard ?_⟩
            rw [ite_eq_right (show truth true ≠ 0 by decide)]
            exact (load_run host read i).seq arm
      · have selected := (ite_eq_right inside).symm.trans ok
        cases branch : Memory.executeMeter p a n cur t with
        | mk res cost =>
          rw [branch] at selected
          cases selected
          obtain ⟨stops,arm⟩ := hn (m := t) (exit+1) good.2 clean branch
          rw [decide_eq_false inside] at guard
          rw [instructions]
          refine ⟨fun h => by simp [Code.exits,stops h],choose_run guard ?_⟩
          rw [ite_eq_left (show truth false = 0 from rfl)]
          exact arm
  | loop t b ih =>
    simp only [safeCursors,Bool.and_eq_true] at good
    rw [Memory.executeMeter] at ok
    obtain ⟨live,run⟩ := scan_run host good.1
      (body := instructions p b (cur+t.temps) 1) (Memory.executeMeter p a b (cur+t.temps))
      (fun c h => (ih 1 good.2 c h).2) _ clean ok
    simp only [result,live,Bool.false_eq_true,ite_false,false_implies,true_and]
    exact run

/-- Policy success can be established with the ordinary unrestricted
memory or with the separate initialized-reader and scratch watches. -/
theorem body_run_for (host : Host) (good : supported p.body p.first = true)
    (start : m.stopped = false) (h : Memory.meter p m a = (some out,fee)) :
    Runs p.pages host (code p p.body p.first) ⟨(m.afterGates p).env,m.mem,none⟩ []
      (.next ⟨out.env,out.mem,none⟩ []) fee := by
  simp only [supported,Bool.and_eq_true] at good
  obtain ⟨stop,run⟩ := execute_run host (m := m.afterGates p) (cur := p.first) 0
    good.1 start h
  have clear : out.stopped ≠ true := by
    intro s
    simp [stop s] at good
  rw [result,ite_eq_right clear] at run
  exact run

theorem body_run (host : Host) (good : supported p.body p.first = true)
    (start : m.stopped = false) (h : Memory.meter p m = (some out,fee)) :
    Runs p.pages host (code p p.body p.first) ⟨(m.afterGates p).env,m.mem,none⟩ []
      (.next ⟨out.env,out.mem,none⟩ []) fee :=
  body_run_for host good start h

end Lorenz.Plugin.DirectBody
