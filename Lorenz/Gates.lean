import Lorenz.Stable
import Lorenz.Admission

/-!
# Evidence for a failed admission gate

A concrete denial describes the first error returned by `Prog.attempt`.
A bounded word evaluator may prove that the next gate costs more than
the remaining steps without computing the full cost. For a fixed pool
with free choice of steps and frames, a cell deficit instead gives a
lower bound on the selected path. A larger pool can pick another path.
A hypothetical profile imposes no admission checks.
-/
namespace Lorenz.Evaluate
open Store

abbrev Code := Prog Op

inductive Mode where
  | profile (draw : Option Nat := none)
  | funding
  | budget (steps frames : Nat)

def Mode.draw : Mode → Option Nat
  | .profile n => n
  | .funding => none
  | .budget n _ => some n

def Mode.after (u : Usage) : Mode → Mode
  | .profile n => .profile (n.map u.steps.remaining)
  | .funding => .funding
  | .budget n k => .budget (u.steps.remaining n) (u.frames.remaining k)

def Mode.Paid (m : Mode) (s : Nat) (u : Usage) : Prop :=
  match m with
  | .profile _ => True
  | .funding => u.cells.peak ≤ s
  | .budget n k => u.Fits ⟨n,s,k⟩

instance (m : Mode) (s : Nat) (u : Usage) : Decidable (m.Paid s u) := by
  cases m <;> unfold Mode.Paid <;> infer_instance

variable {α β γ : Type} {p : Code α β} {q : Code β γ} {a : α} {s t : Nat} {m : Mode}
  {x y : Usage}

theorem Mode.paid_zero (m : Mode) (s : Nat) : m.Paid s .zero := by
  cases m
  · trivial
  · exact Nat.zero_le _
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem Mode.paid_more (h : m.Paid s x) (le : s ≤ t) : m.Paid t x := by
  cases m with
  | profile => trivial
  | funding => exact Nat.le_trans h le
  | budget => exact ⟨h.1,Nat.le_trans h.2.1 le,h.2.2⟩

theorem Mode.paid_seq (valid : x.Valid) (left : m.Paid s x)
    (right : (m.after x).Paid (x.cells.remaining s) y) : m.Paid s (x.seq y) := by
  cases m with
  | profile => trivial
  | funding => exact (Demand.seq_fits valid.2.1 ..).mpr ⟨left,right⟩
  | budget n k => exact (Usage.seq_fits valid y ⟨n,s,k⟩).mpr ⟨left,right⟩

theorem Mode.dispatch (n k : Nat) :
    (.budget n k : Mode).after Prog.dispatch = .budget (n-1) (k-1) := by
  simp only [Mode.after,Prog.dispatch,Demand.remaining,Demand.ofGate,Mode.budget.injEq]
  omega

theorem Mode.paid_call (enter : m.Paid s Prog.dispatch) (body : (m.after Prog.dispatch).Paid s x) :
    m.Paid s x.invoke := by
  cases m with
  | profile => trivial
  | funding => exact body
  | budget n k =>
    apply (Prog.invoke_fits x ⟨n,s,k⟩).mpr
    refine ⟨enter,?_⟩
    rw [Mode.dispatch] at body
    exact body

/-- The available amounts are local to the failing gate. -/
inductive Deficit where
  | gate (why : Prog.Denied)
  | word (steps : Nat)
  | cells (need available : Nat)
  deriving Repr

def Deficit.Describes (d : Deficit) (why : Prog.Denied) : Prop :=
  match d with
  | .gate w => why = w
  | .word n => why.available.steps = n ∧ n < why.need.steps
  | .cells _ _ => False

def Deficit.Evidence (d : Deficit) (p : Code α β) (a : α) (s : Nat) (m : Mode) : Prop :=
  match m with
  | .profile _ => False
  | .funding =>
    match d with
    | .cells need avail => avail < need ∧ s + (need - avail) ≤ (p.run sem a s).2.cells.peak
    | _ => False
  | .budget n k =>
    ∃ why, p.attempt sem a ⟨n,s,k⟩ = .error why ∧ d.Describes why

namespace Deficit
variable {d : Deficit}

/-- Every finite-budget diagnosis entails rejection in the reference semantics. -/
theorem Evidence.denied {n k : Nat} (h : d.Evidence p a s (.budget n k)) :
    p.admit sem a ⟨n,s,k⟩ = none := by
  obtain ⟨why,err,_⟩ := h
  simp [Prog.admit,err,Except.toOption]

/-- No choice of steps and frames can pay this path at the supplied size. -/
theorem Evidence.noFunding (h : d.Evidence p a s .funding) (n k : Nat) :
    p.admit sem a ⟨n,s,k⟩ = none := by
  cases e : p.admit sem a ⟨n,s,k⟩ with
  | none => rfl
  | some out =>
    have fits := (Prog.admit_iff Store.valid _ _ _ _).mp e
    cases d <;> simp only [Evidence] at h
    have paid : (p.run sem a s).2.cells.peak ≤ s := by rw [fits.1]; exact fits.2.2.1
    omega

theorem left (q : Code β γ) (bad : d.Evidence p a s m) :
    d.Evidence (.seq p q) a s m := by
  cases m with
  | profile => exact bad
  | funding =>
    cases d with
    | cells => exact ⟨bad.1,Nat.le_trans bad.2 (Nat.le_max_left ..)⟩
    | _ => exact bad
  | budget n k =>
    obtain ⟨why,err,desc⟩ := bad
    refine ⟨why,?_,desc⟩
    rw [Prog.attempt,err]
    rfl

theorem right {out : β × Usage} (exactRun : p.run sem a s = out)
    (ok : m.Paid s out.2)
    (bad : d.Evidence q out.1 (out.2.cells.remaining s) (m.after out.2)) :
    d.Evidence (.seq p q) a s m := by
  cases m with
  | profile => exact bad
  | funding =>
    cases d with
    | cells need avail =>
      have valid : out.2.cells.Valid := exactRun ▸ (Prog.run_valid Store.valid p a s).2.1
      have bal := Demand.balance valid ok
      refine ⟨bad.1,?_⟩
      have next : out.2.cells.remaining s + (need - avail) ≤
          (q.run sem out.1 (out.2.cells.remaining s)).2.cells.peak := bad.2
      simp only [Prog.run,Prog.thenRun,exactRun,Usage.seq,Demand.seq]
      omega
    | _ => exact bad
  | budget n k =>
    let b : Budget := ⟨n,s,k⟩
    have yes := (Prog.admit_iff Store.valid p a b out).mpr ⟨exactRun,ok⟩
    have first : p.attempt sem a b = .ok out := by
      unfold Prog.admit at yes
      cases eq : p.attempt sem a b <;> simp [eq,Except.toOption] at yes ⊢
      exact yes
    obtain ⟨why,err,desc⟩ := bad
    refine ⟨why,?_,desc⟩
    change (p.seq q).attempt sem a b = _
    rw [Prog.attempt,first]
    change ((q.attempt sem out.1 (out.2.remaining b)).map
      fun t => (t.1,out.2.seq t.2)) = .error why
    change q.attempt sem out.1 (out.2.remaining b) = .error why at err
    rw [err]
    rfl

theorem first (c : γ) (bad : d.Evidence p a s m) :
    d.Evidence (.first p) (a,c) s m := by
  cases m with
  | profile | funding => exact bad
  | budget =>
    obtain ⟨why,err,desc⟩ := bad
    refine ⟨why,?_,desc⟩
    rw [Prog.attempt,err]
    rfl

def missing (u : Usage) (b : Budget) (h : ¬u.Fits b) : Prog.Denied :=
  ⟨⟨u.steps.peak,u.cells.peak,u.frames.peak⟩,b,by unfold Usage.Fits at h; dsimp; omega⟩

theorem call (ok : m.Paid s Prog.dispatch)
    (bad : d.Evidence p a s (m.after Prog.dispatch)) :
    d.Evidence (.call p) a s m := by
  cases m with
  | profile | funding => exact bad
  | budget n k =>
    let b : Budget := ⟨n,s,k⟩
    have paid : Prog.dispatch.Fits b := ok
    rw [Mode.dispatch] at bad
    obtain ⟨why,err,desc⟩ := bad
    refine ⟨why,?_,desc⟩
    change (if h : Prog.dispatch.Fits b then (p.attempt sem a (Prog.enter b)).map
      (fun r => (r.1,r.2.invoke)) else .error (missing Prog.dispatch b h)) = .error why
    change p.attempt sem a (Prog.enter b) = .error why at err
    rw [dite_eq_left paid,err]
    rfl

end Deficit

/-- The gate about to be paid. It can be a dispatch, a tick or a primitive. -/
structure Gate (p : Code α β) (a : α) (s : Nat) (u : Usage) : Prop where
  cells : u.cells.peak ≤ (p.run sem a s).2.cells.peak
  failed : ∀ n k, ∀ h : ¬u.Fits ⟨n,s,k⟩,
    p.attempt sem a ⟨n,s,k⟩ = .error (Deficit.missing u ⟨n,s,k⟩ h)

theorem Gate.prim (op : Op α β) (a : α) (s : Nat) :
    Gate (.prim op) a s (sem op a s).2 := by
  refine ⟨Nat.le_refl _,?_⟩
  intro n k h
  let b : Budget := ⟨n,s,k⟩
  change (if ok : (sem op a s).2.Fits b then Except.ok (sem op a s)
    else Except.error (Deficit.missing (sem op a s).2 b ok)) = _
  rw [dite_eq_right h]

theorem Gate.tick (a : α) (s cost : Nat) : Gate (.tick cost) a s (.tick cost) := by
  refine ⟨Nat.le_refl _,?_⟩
  intro n k h
  let b : Budget := ⟨n,s,k⟩
  change (if ok : (Usage.tick cost).Fits b then Except.ok (a,Usage.tick cost)
    else Except.error (Deficit.missing (.tick cost) b ok)) = _
  rw [dite_eq_right h]

theorem Gate.dispatch (p : Code α β) (a : α) (s : Nat) :
    Gate (.call p) a s Prog.dispatch := by
  refine ⟨Nat.zero_le _,?_⟩
  intro n k h
  let b : Budget := ⟨n,s,k⟩
  change (if ok : Prog.dispatch.Fits b then (p.attempt sem a (Prog.enter b)).map
    (fun r => (r.1,r.2.invoke)) else .error (Deficit.missing Prog.dispatch b ok)) = _
  rw [dite_eq_right h]

inductive Fault (p : Code α β) (a : α) (s : Nat) (m : Mode) where
  | limit (message : String)
  | denied (d : Deficit) (proof : d.Evidence p a s m)

def Fault.lift {δ : Type} {r : Code γ δ} {c : γ} {z : Mode}
    (f : ∀ {d : Deficit}, d.Evidence p a s m → d.Evidence r c t z) :
    Fault p a s m → Fault r c t z
  | .limit msg => .limit msg
  | .denied d h => .denied d (f h)

def Gate.reject {u : Usage} (gate : Gate p a s u) (bad : ¬m.Paid s u) : Fault p a s m :=
  match m with
  | .profile _ => False.elim (bad trivial)
  | .funding =>
    have small : s < u.cells.peak := Nat.lt_of_not_ge bad
    .denied (.cells u.cells.peak s) ⟨small,by have := gate.cells; omega⟩
  | .budget n k =>
    .denied (.gate (Deficit.missing u ⟨n,s,k⟩ bad)) ⟨_,gate.failed n k bad,rfl⟩

/-- A failing preflight certifies the shortfall without running the edit. -/
def Fault.word {i j : Static.Kind} (e : Static.Edit i j) (a : i.denote) (s n k : Nat)
    (h : ¬e.actual a ≤ n) : Fault (.prim (.edit e)) a s (.budget n k) :=
  have bad : ¬(sem (.edit e) a s).2.Fits ⟨n,s,k⟩ := fun ok => h ok.1
  .denied (.word n) ⟨_,(Gate.prim (.edit e) a s).failed n k bad,rfl,Nat.lt_of_not_ge h⟩

end Lorenz.Evaluate
