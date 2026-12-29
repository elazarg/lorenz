import Lorenz.Profile
import Lorenz.Check

/-!
# A finite bound on the reference storage sweep

A bound `s` on the cell peak at *every* larger pool makes all reservations
succeed at `s`. Otherwise the first refusal would become a success at a
larger pool and charge more than `s`. Conversely a paid path with no
refusals has constant usage above its starting pool.

Every finite jump increases the probed pool, even on a hypothetical
path with an unpaid allocation. From `start`, at most `s - start` jumps
therefore suffice for the reference table. The executable checker has
separate limits on work and on the number of changes it will explore.
-/
namespace Lorenz.Store
variable {α β γ : Type}

/-- The same ceiling must cover all larger pools, including other branches. -/
def BoundedPeak (p : Prog Op α β) (a : α) (s : Nat) : Prop :=
  ∀ n, s ≤ n → (p.run sem a n).2.cells.peak ≤ s

/-- A paid, stable prefix passes each additional cell to the suffix.
To test a suffix with `u` free cells, add `u - d.remaining s` cells at entry.
The whole-program bound then gives the required bound for that suffix. -/
private theorem clearSeqOfBound (p : Prog Op α β) (q : Prog Op β γ)
    (hp : ∀ a s, BoundedPeak p a s → Clear (p.history sem observe a s))
    (hq : ∀ b s, BoundedPeak q b s → Clear (q.history sem observe b s))
    (a : α) (s : Nat) (bound : BoundedPeak (.seq p q) a s) :
    Clear ((p.seq q).history sem observe a s) := by
  have left : BoundedPeak p a s := by
    intro n le
    exact Nat.le_trans (Nat.le_max_left ..) (bound n le)
  have stableP := hp a s left
  rw [Prog.history, clear_append]
  refine ⟨stableP, hq _ _ ?_⟩
  intro u lo
  let d := (p.run sem a s).2.cells
  have valid : d.Valid := (Prog.run_valid Store.valid p a s).2.1
  have enough : d.peak ≤ s := left s (Nat.le_refl _)
  let n := s + (u - d.remaining s)
  have sn : s ≤ n := Nat.le_add_right ..
  have selected : (p.run sem a n) = p.run sem a s := (stable p a sn stableP).1
  change d.remaining s ≤ u at lo
  have cells : d.remaining n = u := by
    have balance := Demand.balance valid enough
    unfold n
    rw [Demand.remaining]
    omega
  have whole := bound n sn
  simp only [Prog.run, Prog.thenRun, selected, Usage.seq] at whole
  change (d.seq (q.run sem (p.run sem a s).1 (d.remaining n)).2.cells).peak ≤ s at whole
  rw [cells] at whole
  exact ((Demand.seq_fits valid _ _).mp whole).2

private theorem clearReserveOfBound (b : Buffer) (w s : Nat)
    (h : BoundedPeak (.prim (.reserve w)) b s) :
    Clear ((Prog.prim (.reserve w)).history sem observe b s) := by
  by_cases spare : b.data.length + w ≤ b.cap
  · simp only [Prog.history,observe,sem,Buffer.reserve,spare,dite_true]; rfl
  let need := max (b.data.length + w) (2*b.cap)
  have room : need ≤ s := by
    have bound := h (max s need) (Nat.le_max_left ..)
    have paid : need ≤ max s need := Nat.le_max_right ..
    simp only [Prog.run,sem,Buffer.reserveUsage,spare,ite_false] at bound
    simpa only [need, ite_eq_left paid, Demand.ofGate] using bound
  unfold need at room
  simp only [Prog.history,observe,sem,Buffer.reserve,spare,dite_false,ite_eq_left room]
  rfl

theorem clearOfBound (p : Prog Op α β) (a : α) (s : Nat)
    (h : BoundedPeak p a s) : Clear (p.history sem observe a s) := by
  induction p generalizing s with
  | seq x y ih ik => exact clearSeqOfBound x y ih ik a s h
  | first p ih => exact ih a.1 s h
  | call p ih => exact ih a s h
  | branch x y ih ik => cases a with
    | inl x => exact ih x s h
    | inr y => exact ik y s h
  | @loop _ n body ih =>
    induction n generalizing a s with
    | zero => rfl
    | succ n hk => exact clearSeqOfBound body (.loop n body) ih hk a s h
  | prim op =>
    cases op
    case reserve w => exact clearReserveOfBound a w s h
    case request w => exact clearReserveOfBound a.1 (min a.2.toNat w) s h
    all_goals rfl
  | _ => rfl

theorem boundedPeak_iff (p : Prog Op α β) (a : α) (s : Nat) :
    BoundedPeak p a s ↔ (p.run sem a s).2.cells.peak ≤ s ∧ Clear (p.history sem observe a s) := by
  refine ⟨fun h => ⟨h s (Nat.le_refl _),clearOfBound p a s h⟩,?_⟩
  rintro ⟨enough,ok⟩ n le
  rwa [(stable p a le ok).1]

private theorem safeReserve (b : Buffer) (w s : Nat) :
    SafeUntil ((Prog.prim (.reserve w)).history sem observe b s) 0 := by
  cases ready : b.reserve w s with
  | inl p => simp only [Prog.history,observe,sem,ready]; rfl
  | inr old =>
    have small := ((Buffer.refused_iff ..).mp ready).2
    simp [SafeUntil,Prog.history,observe,sem,ready,Event.safe]
    omega

/-- A recorded refusal always has a strictly positive local shortfall. -/
theorem safeZero (p : Prog Op α β) (a : α) (s : Nat) :
    SafeUntil (p.history sem observe a s) 0 := by
  induction p generalizing s with
  | seq x y ih ik => rw [Prog.history,safe_append]; exact ⟨ih _ _,ik _ _⟩
  | first p ih => exact ih a.1 s
  | call p ih => exact ih a s
  | branch x y ih ik => cases a with
    | inl x => exact ih x s
    | inr y => exact ik y s
  | @loop _ n body ih =>
    induction n generalizing a s with
    | zero => rfl
    | succ n hk =>
      rw [Prog.history,Prog.historyLoop,safe_append]
      exact ⟨ih _ _,hk _ _⟩
  | prim op =>
    cases op
    case reserve w => exact safeReserve a w s
    case request w => exact safeReserve a.1 (min a.2.toNat w) s
    all_goals rfl
  | _ => rfl

theorem jump_above {es : List Event} {extra g : Nat} (safe : SafeUntil es extra)
    (h : jump es = some g) : extra < g := by
  induction es generalizing g with
  | nil => contradiction
  | cons e es ih =>
    simp only [SafeUntil,List.all_cons,Bool.and_eq_true] at safe
    cases e
    case refused w d =>
      have pos : extra < d := of_decide_eq_true safe.1
      simp only [jump,Option.some.injEq] at h
      subst g
      cases j : jump es with
      | none => simpa using pos
      | some n => exact Nat.lt_min.mpr ⟨pos,ih safe.2 j⟩
    all_goals exact ih safe.2 h

theorem jump_clear {es : List Event} (ok : Clear es) : jump es = none := by
  cases eq : jump es with
  | none => rfl
  | some g => exact (Nat.lt_irrefl _ (jump_above (ok.safe g) eq)).elim

end Lorenz.Store

namespace Lorenz.Profile
open Store Verify

/-- The distance to any clear history bounds the remaining number of changes. -/
theorem table_complete_of_clear {p : Program} {k : Nat} (ok : Clear (p.history sem observe () k))
    (s fuel : Nat) (enough : k ≤ s + fuel) : ∃ rs, table p s fuel = some rs := by
  induction fuel generalizing s with
  | zero =>
    have clear : Clear (p.history sem observe () s) := by
      rwa [(stable p () (by simpa using enough) ok).2]
    have gap : (row p s).gap = none := by simp only [row,Prog.trace_eq,jump_clear clear]
    simp [table,gap]
  | succ n ih =>
    cases gap : (row p s).gap with
    | none => simp [table,gap]
    | some g =>
      have pos := jump_above (safeZero p () s) (g := g)
        (by simpa only [row,Prog.trace_eq] using gap)
      obtain ⟨rs,complete⟩ := ih (s+g) (by omega)
      exact ⟨row p s :: rs,by simp [table,gap,complete]⟩

/-- Even without a static price, some finite reference table covers
every pool starting at `s`. This is independent of executable limits. -/
theorem table_complete (p : Program) (s : Nat) :
    ∃ fuel rs, table p s fuel = some rs := by
  obtain ⟨k,ok⟩ := exists_clear p ()
  exact ⟨k - s,table_complete_of_clear ok s _ (by omega)⟩

end Lorenz.Profile

namespace Lorenz.Static.Block
open Store

theorem portableClear (p : Block unitSize unitSize) (env : Providers) (s : Nat)
    (above : p.portableQuote.cells.peak ≤ s) :
    Clear ((p.link env).history sem observe () s) :=
  clearOfBound _ _ _ (fun n _ => Nat.le_trans (p.portable_bound env n).2.1.1 above)

theorem quoteClear (p : Block unitSize unitSize) (s : Nat)
    (above : p.quote.cells.peak ≤ s) :
    Clear (p.code.history sem observe () s) :=
  clearOfBound _ _ _ (fun n _ => Nat.le_trans (p.quote_sound n).2.1.1 above)

/-- One fuel bound works for every compatible provider, including replacements. -/
theorem uniformProfileBound (p : Block unitSize unitSize) (env : Providers) (s : Nat) :
    ∃ rows, Profile.table (p.link env) s (p.portableQuote.cells.peak - s) = some rows :=
  Profile.table_complete_of_clear (p.portableClear env _ (Nat.le_refl _)) s _ (by omega)

/-- A fixed link can use its own quote. -/
theorem linkedProfileBound (p : Block unitSize unitSize) (s : Nat) :
    ∃ rows, Profile.table p.code s (p.quote.cells.peak - s) = some rows :=
  Profile.table_complete_of_clear (p.quoteClear _ (Nat.le_refl _)) s _ (by omega)

/-- Each provider stabilizes by the same threshold. Its delivered values can differ. -/
theorem portableStable (p : Block unitSize unitSize) (env : Providers) {s t : Nat}
    (above : p.portableQuote.cells.peak ≤ s) (le : s ≤ t) :
    (p.link env).trace sem observe () t = (p.link env).trace sem observe () s := by
  exact stable_trace _ _ le (by rw [Prog.trace_eq]; exact p.portableClear env s above)

end Lorenz.Static.Block
