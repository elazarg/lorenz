import Lorenz.Trace

/-!
# Algebra of admitted traces

Reassociating a sequence must respect the amount of storage available at
each gate. An unfunded hypothetical execution can saturate at zero and
then release storage. Keep the entire observation on admission, and
compare rejected programs by rejection alone.
-/
namespace Lorenz.Prog

variable {Op : Type → Type → Type} {E α β γ δ ε ζ : Type}
  {sem : Sem Op} {watch : Observer Op E}

/-- Observe the value, the exact usage and the ordered history. -/
def admittedTrace (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β)
    (a : α) (b : Budget) : Option ((β × Usage) × List E) :=
  let r := p.trace sem watch a b.cells
  if r.1.2.Fits b then some r else none

theorem admittedTrace_iff (ok : Valid sem) (p : Prog Op α β) (a : α) (b : Budget)
    (r : (β × Usage) × List E) :
    p.admittedTrace sem watch a b = some r ↔
    p.admit sem a b = some r.1 ∧ p.history sem watch a b.cells = r.2 := by
  rw [admit_iff ok]
  simp only [admittedTrace,trace_eq]
  rcases r with ⟨out,es⟩
  split <;> simp_all [eq_comm] <;> grind

def combineTraces (u : (β × Usage) × List E) (v : (γ × Usage) × List E) :=
  ((v.1.1,u.1.2.seq v.1.2), u.2 ++ v.2)

theorem admittedTrace_seq (ok : Valid sem) (x : Prog Op α β) (y : Prog Op β γ)
    (a : α) (b : Budget) :
    (x.seq y).admittedTrace sem watch a b =
      (x.admittedTrace sem watch a b).bind fun u =>
        (y.admittedTrace sem watch u.1.1 (u.1.2.remaining b)).map (combineTraces u) := by
  simp only [admittedTrace,trace_eq,history,run,thenRun,Usage.seq_fits (run_valid ok x a b.cells)]
  by_cases paid : (x.run sem a b.cells).2.Fits b
  · simp only [paid, ite_true, true_and, Option.bind_some, Usage.remaining]
    split <;> rename_i h <;> simp [h,combineTraces]
  · simp [paid]

private theorem good (ok : Valid sem) {p : Prog Op α β} {a : α} {b : Budget}
    {r : (β × Usage) × List E} (h : p.admittedTrace sem watch a b = some r) :
    r.1.2.Valid ∧ r.1.2.Fits b := by
  obtain ⟨eq,fits⟩ := (admit_iff ok p a b _).mp ((admittedTrace_iff ok p a b r).mp h).1
  exact ⟨eq ▸ run_valid ok p a b.cells, fits⟩

/-- Parenthesization does not change any funded observation. -/
theorem admittedTrace_assoc (ok : Valid sem) (x : Prog Op α β)
    (y : Prog Op β γ) (z : Prog Op γ δ) :
    ((x.seq y).seq z).admittedTrace sem watch =
      (x.seq (y.seq z)).admittedTrace sem watch := by
  funext a b
  simp only [admittedTrace_seq ok]
  cases hx : x.admittedTrace sem watch a b with
  | none => rfl
  | some u =>
    simp only [Option.bind_some]
    cases hy : y.admittedTrace sem watch u.1.1 (u.1.2.remaining b) with
    | none => rfl
    | some v =>
      obtain ⟨valid,paid⟩ := good ok hx
      have both := (Usage.seq_fits valid v.1.2 b).mpr ⟨paid,(good ok hy).2⟩
      simp only [Option.map_some,Option.bind_some,combineTraces,Usage.remaining_seq valid both]
      cases z.admittedTrace sem watch v.1.1 (v.1.2.remaining (u.1.2.remaining b)) <;>
        simp [combineTraces, Usage.seq_assoc, List.append_assoc]

theorem admittedTrace_congr (ok : Valid sem) {x x' : Prog Op α β} {y y' : Prog Op β γ}
    (hx : x.admittedTrace sem watch = x'.admittedTrace sem watch)
    (hy : y.admittedTrace sem watch = y'.admittedTrace sem watch) :
    (x.seq y).admittedTrace sem watch = (x'.seq y').admittedTrace sem watch := by
  funext a b
  simp only [admittedTrace_seq ok,hx,hy]

private theorem remaining_zero (n : Nat) : Usage.zero.cells.remaining n = n := by
  simp [Usage.zero,Demand.zero,Demand.remaining]

/-- Routing the selected payload, then branching, is equivalent to
performing that routing in the chosen arm. -/
theorem admittedTrace_route (ok : Valid sem) (unpack : Prog Op α β)
    (left : Prog Op β δ) (right : Prog Op γ δ) :
    ((branch (unpack.seq .inl) .inr).seq (branch left right)).admittedTrace sem watch =
      (branch (unpack.seq left) right).admittedTrace sem watch := by
  funext choice b
  cases choice with
  | inl x =>
    simp only [admittedTrace,trace_eq,run,history,thenRun,Sum.elim_inl,
      Usage.seq_zero (run_valid ok unpack x b.cells),List.append_nil]
  | inr y =>
    simp [admittedTrace,trace_eq,run,history,thenRun,remaining_zero]

/-- A split, a choice of payload and an unpack can be presented as a
single conditional. Both continuations may contain further operations. -/
theorem admittedTrace_conditional (ok : Valid sem) (request : Prog Op α β)
    (choose : Prog Op β (Sum γ δ)) (unpack : Prog Op γ ε)
    (left : Prog Op ε ζ) (right : Prog Op δ ζ) :
    ((request.seq (choose.seq (branch (unpack.seq .inl) .inr))).seq
      (branch left right)).admittedTrace sem watch =
    (request.seq (choose.seq (branch (unpack.seq left) right))).admittedTrace sem watch := by
  rw [admittedTrace_assoc ok]
  apply admittedTrace_congr ok rfl
  rw [admittedTrace_assoc ok]
  exact admittedTrace_congr ok rfl (admittedTrace_route ok unpack left right)

/-- Structural identities inserted as block boundaries are silent. -/
theorem admittedTrace_skip_left (x : Prog Op α β) :
    (skip.seq x).admittedTrace sem watch = x.admittedTrace sem watch := by
  funext a b
  simp [admittedTrace,trace_eq,run,history,thenRun,remaining_zero]

theorem admittedTrace_skip_right (ok : Valid sem) (x : Prog Op α β) :
    (x.seq skip).admittedTrace sem watch = x.admittedTrace sem watch := by
  funext a b
  simp [admittedTrace,trace_eq,run,history,thenRun,Usage.seq_zero (run_valid ok x a b.cells)]

/-- Equality of admitted observations is preserved under every
constructor with a program argument. -/
theorem admittedTrace_first {x y : Prog Op α β}
    (eq : x.admittedTrace sem watch = y.admittedTrace sem watch) :
    (x.first (γ := γ)).admittedTrace sem watch = y.first.admittedTrace sem watch := by
  funext ⟨a,c⟩ b
  have same := congrFun (congrFun eq a) b
  have h := congrArg (Option.map (fun r : (β × Usage) × List E =>
    (((r.1.1,c),r.1.2),r.2))) same
  simp only [admittedTrace,trace_eq,run,history] at h ⊢
  split <;> split <;> simp_all

theorem admittedTrace_branch {x y : Prog Op α γ} {z w : Prog Op β γ}
    (l : x.admittedTrace sem watch = y.admittedTrace sem watch)
    (r : z.admittedTrace sem watch = w.admittedTrace sem watch) :
    (x.branch z).admittedTrace sem watch = (y.branch w).admittedTrace sem watch := by
  funext c b
  cases c with
  | inl a => simpa only [admittedTrace,trace_eq,run,history,Sum.elim_inl]
      using congrFun (congrFun l a) b
  | inr a => simpa only [admittedTrace,trace_eq,run,history,Sum.elim_inr]
      using congrFun (congrFun r a) b

private theorem unfold_visit (n : Nat) (x : Prog Op α α) :
    (loop (n+1) x).admittedTrace sem watch =
      (x.seq (loop n x)).admittedTrace sem watch := by
  funext a b
  simp only [admittedTrace,trace_eq,run,history,iter,historyLoop]

theorem admittedTrace_loop (ok : Valid sem) {x y : Prog Op α α}
    (eq : x.admittedTrace sem watch = y.admittedTrace sem watch) (n : Nat) :
    (loop n x).admittedTrace sem watch = (loop n y).admittedTrace sem watch := by
  induction n with
  | zero =>
    funext a b
    simp only [admittedTrace,trace_eq,run,history,iter,historyLoop]
  | succ n ih =>
    rw [unfold_visit,unfold_visit]
    exact admittedTrace_congr ok eq ih

private theorem called (x : Prog Op α β) (a : α) (b : Budget) :
    x.call.admittedTrace sem watch a b =
      if dispatch.Fits b then
        (x.admittedTrace sem watch a (enter b)).map fun r =>
          ((r.1.1,r.1.2.invoke),r.2)
      else none := by
  have cells : (enter b).cells = b.cells := rfl
  simp only [admittedTrace,trace_eq,run,history,invoke_fits,cells]
  by_cases h : dispatch.Fits b
  · simp only [h,ite_true,true_and]
    split <;> simp
  · simp [h]

theorem admittedTrace_call {x y : Prog Op α β}
    (eq : x.admittedTrace sem watch = y.admittedTrace sem watch) :
    x.call.admittedTrace sem watch = y.call.admittedTrace sem watch := by
  funext a b
  rw [called,called,eq]

end Lorenz.Prog
