import Lorenz.Wasm.DirectRun

/-!
# Reusing the effect-free instruction proofs

The larger machine executes every successfully evaluated prefix with
the same stack, locals and cost. In particular neither the linear
memory nor the publication record changes.
-/
namespace Lorenz.Wasm.Direct

def liftFlow (mem : Nat → Word) (sent : Option (List Word)) : Prefix.Flow → Flow
  | .next env s => .next ⟨env,mem,sent⟩ s
  | .returned v => .returned v sent

theorem lift_append (a b : List Prefix.Op) : lift (a ++ b) = lift a ++ lift b := by
  induction a <;> simp [lift, *]

variable {code : List Prefix.Op} {env : Env} {s : Stack} {out : Prefix.Flow} {fee : Cost}

private def Single (pages : Nat) (host : Host) (mem : Nat → Word) (sent : Option (List Word))
    (i : Prefix.Op) : Prop :=
  ∀ {env s out fee}, Prefix.step i env s = some (out,fee) →
    Runs pages host [liftOp i] ⟨env,mem,sent⟩ s (liftFlow mem sent out) fee

theorem lift_run (pages : Nat) (host : Host) (h : Prefix.run code env s = some (out,fee))
    (mem : Nat → Word) (sent : Option (List Word) := none) :
    Runs pages host (lift code) ⟨env,mem,sent⟩ s (liftFlow mem sent out) fee := by
  revert env s out fee
  induction code using Prefix.Op.rec_1
      (motive_1 := Single pages host mem sent) with
  | const | get =>
    intro env s out fee h
    cases h
    exact Runs.single (Nat.le_refl 1) fun _ _ => rfl
  | eqz | set | ret =>
    rintro env (_ | ⟨v,s⟩) out fee h <;> cases h
    exact Runs.single (Nat.le_refl 1) fun _ _ => rfl
  | bin op =>
    rintro env (_ | ⟨b,_ | ⟨a,s⟩⟩) out fee h
    · contradiction
    · contradiction
    rw [Prefix.step] at h
    cases e : op.apply a b with
    | none => rw [e] at h; contradiction
    | some v =>
      rw [e] at h
      cases h
      refine Runs.single (Nat.le_refl 1) fun _ _ => ?_
      rw [liftOp,step,e]
      rfl
  | select =>
    rintro env (_ | ⟨test,_ | ⟨b,_ | ⟨a,s⟩⟩⟩) out fee h <;> cases h
    exact Runs.single (Nat.le_refl 1) fun _ _ => rfl
  | cond result yes no hy hn =>
    rintro env (_ | ⟨test,s⟩) out fee h
    · contradiction
    rw [Prefix.step,← apply_ite (fun b => Prefix.run b env [])] at h
    cases a : Prefix.run (if test = 0 then no else yes) env [] with
    | none => rw [a] at h; contradiction
    | some z =>
      rcases z with ⟨flow,c⟩
      rw [a] at h
      have arm : Runs pages host (if test = 0 then lift no else lift yes)
          ⟨env,mem,sent⟩ [] (liftFlow mem sent flow) c := by
        by_cases hv : test = 0
        · rw [ite_eq_left hv] at a ⊢
          exact hn a
        · rw [ite_eq_right hv] at a ⊢
          exact hy a
      cases flow with
      | returned v =>
        cases h
        refine Runs.single (show 1 ≤ 1+c.ops by omega) fun n en => ?_
        rw [liftOp,step,arm n (by change 1+c.ops ≤ n+1 at en; omega)]
        rfl
      | next w cells =>
        change ((if cells.length = result.toNat then some (Prefix.Flow.next w (cells ++ s))
          else none).bind fun o => some (o,labelCost s c)) = some (out,fee) at h
        by_cases len : cells.length = result.toNat
        · rw [ite_eq_left len] at h
          cases h
          refine Runs.single (show 1 ≤ 1+c.ops by omega) fun n en => ?_
          rw [liftOp,step,arm n (by change 1+c.ops ≤ n+1 at en; omega)]
          change ((if cells.length = result.toNat then some (Flow.next ⟨w,mem,sent⟩ (cells ++ s))
            else none).bind fun o => some (o,labelCost s c)) = _
          rw [ite_eq_left len]
          rfl
        · rw [ite_eq_right len] at h
          contradiction
  | nil =>
    intro env s out fee h
    cases h
    exact Runs.nil _ _ _ _
  | cons i tail first rest =>
    intro env s out fee h
    rw [Prefix.run] at h
    cases a : Prefix.step i env s with
    | none => rw [a] at h; contradiction
    | some z =>
      rcases z with ⟨flow,c⟩
      rw [a] at h
      cases flow with
      | returned v =>
        cases h
        exact (first a).stops (lift tail)
      | next w t =>
        simp only [bind,Option.bind_some,Option.bind_eq_some_iff,pure,Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨o,d⟩,run,rfl,rfl⟩ := h
        exact (first a).seq (rest run)

/-- Expressions run over an arbitrary untouched operand tail. -/
theorem Runs.expr {m : State} {e : Expr} {v : Word}
    (pages : Nat) (host : Host) (h : e.eval m.env = some v) (s : Stack) :
    Runs pages host (lift (Prefix.expr e)) m s (.next m (v::s))
      (Prefix.pushCost (e.spent m.env) s) :=
  lift_run pages host (Prefix.expr_run h s) m.mem m.sent

end Lorenz.Wasm.Direct
