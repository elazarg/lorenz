import Lorenz.Plugin.GateInput

/-!
# From instruction execution to the admission meter

The expression proof works above the saved grant operand. The two
assignment lists may share price fragments without changing grant locals.
A failed test returns through the enclosing function. Success leaves
the value stack empty and all saved locals ready for the body.
-/
namespace Lorenz.Plugin.GateCode
open Wasm Wasm.Prefix

private theorem save_run (w u : Env) (slot : Nat) (es : List Expr)
    (ok : Saves.run w slot es = some u) :
    run (save slot es) w [] = some (.next u [],Saves.spent w slot es) := by
  induction es generalizing w slot with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [Saves.run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,k⟩ := ok
    have put : run [.set slot] w [v] = some (.next (store w slot v) [],⟨1,0,0⟩) := by
      rw [single,step]; rfl
    rw [save,seq (seq (expr_run h []) put) (ih _ _ k)]
    simp [combine,pushCost,Saves.spent,h,Cost.save]

private theorem price_run (w : Env) (i : Nat) (e : Expr) {v : Word}
    (ok : e.eval w = some v) :
    run (price i e) w [] =
      let c := Memory.priceTest (e.spent w)
      if w i < v then some (.returned 0,appendCost c Memory.ret) else some (.next w [],c) := by
  have test : (Expr.bin .lt (.get i) e).eval w = some (truth (w i < v)) := by
    rw [Expr.eval,Expr.eval,ok]; rfl
  have check := expr_run test []
  have stop := reject_run w (w i < v)
  by_cases bad : w i < v
  · simp only [decide_eq_true bad,ite_true] at check stop
    rw [price,seq check stop]
    simp only [combine,pushCost,Expr.spent,Cost.binary,List.length_nil,Memory.priceTest,
      Memory.ret,appendCost,ite_eq_left bad,Option.some.injEq,Prod.mk.injEq,Cost.mk.injEq,true_and]
    omega
  · simp only [decide_eq_false bad,Bool.false_eq_true,ite_false] at check stop
    rw [price,seq check stop]
    simp only [combine,pushCost,Expr.spent,Cost.binary,List.length_nil,Memory.priceTest,
      ite_eq_right bad,Option.some.injEq,Prod.mk.injEq,Cost.mk.injEq,true_and]
    omega

private theorem frames_run (w : Env) :
    run frames w [] =
      if w 3 = 0 then some (.returned 0,appendCost Memory.wordTest Memory.ret)
      else some (.next w [],Memory.wordTest) := by
  have test : (Expr.eqz (.get 3)).eval w = some (truth (w 3 == 0)) := rfl
  have check := expr_run test []
  have stop := reject_run w (w 3 == 0)
  by_cases bad : w 3 = 0
  · simp only [bad,beq_self_eq_true,ite_true] at check stop
    rw [frames,seq check stop,ite_eq_left bad]; rfl
  · simp only [beq_eq_false_iff_ne.mpr bad,Bool.false_eq_true,ite_false] at check stop
    rw [frames,seq check stop,ite_eq_right bad]; rfl

def environment (p : Plan) (w : Env) (saves : Batches := {}) :=
  let u := Saves.values (p.gateEnv w) p.arity saves.early
  Saves.values u (p.arity + saves.early.length) saves.late

private theorem join_return (a b r : Cost) :
    combine a (appendCost b r) = appendCost (appendCost a b) r := by
  simp only [combine,appendCost,Nat.add_assoc,Nat.max_assoc]

theorem code_run {p : Plan} (size : Sized p) (arity : 4 ≤ p.arity)
    (w : Env) (saves : Batches) (ok : Bool)
    (valid : (Memory.gateMeter p w saves).1 = some ok) :
    run (code p saves) w [] =
      some (if ok then .next (environment p w saves) [] else .returned 0,
        (Memory.gateMeter p w saves).2) := by
  have first := input_run size w
  have regs := size.space
  have pos := size.positive
  unfold code
  simp only [Memory.gateMeter] at valid ⊢
  by_cases accepted : p.accepts w
  case neg =>
    rw [ite_eq_right accepted] at first
    simp only [ite_eq_left accepted,Option.some.injEq] at valid ⊢
    subst ok
    exact stops (stops (stops (stops (stops first _) _) _) _) _
  rw [ite_eq_left accepted] at first
  simp only [ite_eq_right (not_not_intro accepted)] at valid ⊢
  cases early : Saves.run (p.gateEnv w) p.arity saves.early with
  | none => simp [early] at valid
  | some u =>
    simp only [early] at valid ⊢
    have paid := seq first (save_run _ _ _ _ early)
    have before (i : Nat) (h : i < 4) : u i = w i := by
      rw [Saves.earlier early (by omega),p.gateEnv_local w (by omega)]
    cases work : p.steps.eval u with
    | none => simp [work] at valid
    | some a =>
      simp only [work] at valid ⊢
      have step := price_run u 1 _ work
      simp only [before 1 (by decide)] at step
      by_cases short : w 1 < a
      · simp only [ite_eq_left short,Option.some.injEq] at step valid ⊢
        subst ok
        rw [stops (stops (stops (seq paid step) _) _) _,join_return]
        rfl
      simp only [ite_eq_right short] at step valid ⊢
      have time := seq paid step
      cases late : Saves.run u (p.arity+saves.early.length) saves.late with
      | none => simp [late] at valid
      | some v =>
        simp only [late] at valid ⊢
        have latePaid := seq time (save_run _ _ _ _ late)
        have after (i : Nat) (h : i < 4) : v i = w i := by
          rw [Saves.earlier late (by omega),before i h]
        cases room : p.cells.eval v with
        | none => simp [room] at valid
        | some b =>
          simp only [room] at valid ⊢
          have cell := price_run v 2 _ room
          simp only [after 2 (by decide)] at cell
          by_cases few : w 2 < b
          · simp only [ite_eq_left few,Option.some.injEq] at cell valid ⊢
            subst ok
            rw [stops (seq latePaid cell) _,join_return]
            rfl
          simp only [ite_eq_right few] at cell valid ⊢
          have space := seq latePaid cell
          have depth := frames_run v
          rw [after 3 (by decide)] at depth
          by_cases empty : w 3 = 0
          · simp only [ite_eq_left empty,Option.some.injEq] at depth valid ⊢
            subst ok
            rw [seq space depth,join_return]
            rfl
          · simp only [ite_eq_right empty,Option.some.injEq] at depth valid ⊢
            subst ok
            rw [seq space depth]
            simp only [environment,Saves.values,early,late,Option.getD_some,ite_true]
            rfl

end Lorenz.Plugin.GateCode
