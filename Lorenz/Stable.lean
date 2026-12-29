import Lorenz.Spending

/-!
# Intervals of constant storage behavior

A successful reservation stays successful as a pool grows. Each refusal
records the additional cells it needs. Below the smallest such shortfall,
all decisions, charged resources and dropped values stay the same. Only
the reported shortfalls can change. A path without refusals therefore
covers an unbounded final interval.
-/

namespace Lorenz.Store

def Event.clear : Event → Bool
  | .refused _ _ => false
  | .drop _ | .publish _ | .ready _ | .quota .. => true

def Clear (es : List Event) : Prop := es.all Event.clear = true

instance (es : List Event) : Decidable (Clear es) := by unfold Clear; infer_instance

@[simp] theorem clear_append (xs ys : List Event) :
    Clear (xs ++ ys) ↔ Clear xs ∧ Clear ys := by simp [Clear]

theorem clear_iff (es : List Event) : Clear es ↔ ∀ k d, Event.refused k d ∉ es := by
  rw [Clear, List.all_eq_true]
  constructor
  · intro h k d mem
    have bad := h (.refused k d) mem
    contradiction
  · intro h e mem
    cases e with
    | refused k d => exact (h k d mem).elim
    | ready | drop | publish | quota => rfl

def Event.safe (extra : Nat) : Event → Bool
  | .refused _ d => decide (extra < d)
  | .drop _ | .publish _ | .ready _ | .quota .. => true

def SafeUntil (es : List Event) (extra : Nat) : Prop := es.all (Event.safe extra) = true

instance (es : List Event) (extra : Nat) : Decidable (SafeUntil es extra) := by
  unfold SafeUntil
  infer_instance

@[simp] theorem safe_append (xs ys : List Event) (extra : Nat) :
    SafeUntil (xs ++ ys) extra ↔ SafeUntil xs extra ∧ SafeUntil ys extra := by simp [SafeUntil]

theorem safe_iff (es : List Event) (extra : Nat) :
    SafeUntil es extra ↔ ∀ k d, Event.refused k d ∈ es → extra < d := by
  rw [SafeUntil, List.all_eq_true]
  constructor
  · intro h k d mem
    exact of_decide_eq_true (h (.refused k d) mem)
  · intro h e mem
    cases e with
    | refused k d => exact decide_eq_true (h k d mem)
    | ready | drop | publish | quota => rfl

theorem SafeUntil.mono {es : List Event} {m n : Nat} (h : SafeUntil es n) (le : m ≤ n) :
    SafeUntil es m :=
  (safe_iff es m).mpr fun k d mem => Nat.lt_of_le_of_lt le ((safe_iff es n).mp h k d mem)

theorem Clear.safe {es : List Event} (h : Clear es) (extra : Nat) : SafeUntil es extra :=
  (safe_iff es extra).mpr fun k d mem => ((clear_iff es).mp h k d mem).elim

/-- The first possible change in a reservation decision, as a distance
from the probed storage allowance. No refusals gives no finite endpoint. -/
def jump : List Event → Option Nat
  | [] => none
  | .refused _ d :: es => some (min d ((jump es).getD d))
  | _ :: es => jump es

theorem jump_none {es : List Event} (h : jump es = none) : Clear es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | refused => contradiction
    | ready | drop | publish | quota => exact ih h

theorem jump_some {es : List Event} {n extra : Nat} (h : jump es = some n) (lt : extra < n) :
    SafeUntil es extra := by
  induction es generalizing n with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | ready | drop | publish | quota => exact ih h lt
    | refused k d =>
      simp only [jump, Option.some.injEq] at h
      subst n
      obtain ⟨small, rest⟩ := Nat.lt_min.mp lt
      rw [show Event.refused k d :: es = [.refused k d] ++ es from rfl, safe_append]
      refine ⟨by simp [SafeUntil, Event.safe, small], ?_⟩
      cases hj : jump es with
      | none => exact (jump_none hj).safe _
      | some m => exact ih hj (by simpa [hj] using rest)

variable {α β : Type} {s t : Nat}

/-- Store the cell threshold of a refusal. On an admitted path this lets
one compiled record describe every input in the same interval. -/
def Event.anchor (cells : Nat) : Event → Event
  | .refused w missing => .refused w (cells + missing)
  | e => e

def Event.restore (cells : Nat) : Event → Event
  | .refused w threshold => .refused w (threshold - cells)
  | e => e

@[simp] theorem Event.restore_anchor (n : Nat) (e : Event) :
    (e.anchor n).restore n = e := by cases e <;> simp [anchor,restore]

/-- Saturating subtraction can absorb extra cells on a denied path.
Exact shortfalls only transport if the prefix can actually run. -/
private structure Same (s t : Nat) (d : Demand) (ys xs : List Event) : Prop where
  observations : ∀ ch : Channel, ys.filterMap ch.buffer? = xs.filterMap ch.buffer?
  charges : ys.filterMap Event.charge? = xs.filterMap Event.charge?
  clear : Clear xs → ys = xs
  exact : d.peak ≤ s → ∀ base, ys.map (Event.anchor (base + (t-s))) = xs.map (Event.anchor base)

private theorem Same.fixed {d : Demand} (xs : List Event)
    (h : ∀ n m, xs.map (Event.anchor n) = xs.map (Event.anchor m)) :
    Same s t d xs xs := ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ _ => h _ _⟩

private theorem Same.append {ys xs vs us : List Event} {d e : Demand}
    (a : Same s t d ys xs)
    (b : Same (d.remaining s) (d.remaining t) e vs us) (le : s ≤ t) :
    Same s t (d.seq e) (ys ++ vs) (xs ++ us) := by
  constructor
  · intro ch
    rw [List.filterMap_append, List.filterMap_append, a.observations, b.observations]
  · rw [List.filterMap_append, List.filterMap_append, a.charges, b.charges]
  · intro h
    obtain ⟨l, r⟩ := (clear_append _ _).mp h
    rw [a.clear l, b.clear r]
  · intro paid base
    simp only [Demand.seq] at paid
    have eq : d.remaining t - d.remaining s = t - s := by unfold Demand.remaining; omega
    have right := b.exact (by unfold Demand.remaining; omega) base
    rw [eq] at right
    rw [List.map_append, List.map_append, a.exact (by omega),right]

private theorem reserve_same (b : Buffer) (w : Nat) (le : s ≤ t)
    (ok : SafeUntil ((Prog.prim (Op.reserve w)).history sem observe b s) (t-s)) :
    sem (.reserve w) b t = sem (.reserve w) b s ∧
    Same s t (sem (.reserve w) b s).2.cells ((Prog.prim (Op.reserve w)).history sem observe b t)
      ((Prog.prim (Op.reserve w)).history sem observe b s) := by
  by_cases spare : b.data.length + w ≤ b.cap
  · simp only [Prog.history, observe, sem, Buffer.reserve, Buffer.reserveUsage, spare,
      dite_true, ite_true, Sum.elim_inl]
    exact ⟨trivial, .fixed _ (by intros; rfl)⟩
  by_cases room : max (b.data.length + w) (2*b.cap) ≤ s
  · simp only [Prog.history, observe, sem, Buffer.reserve, Buffer.reserveUsage, spare, room,
      Nat.le_trans room le, dite_false, ite_false, ite_true, Sum.elim_inl]
    exact ⟨trivial, .fixed _ (by intros; rfl)⟩
  · simp [Prog.history, observe, sem, Buffer.reserve, spare, room, SafeUntil,
      Event.safe, Buffer.required] at ok
    have small : ¬ max (b.data.length + w) (2*b.cap) ≤ t := by omega
    simp only [Prog.history, observe, sem, Buffer.reserve, Buffer.reserveUsage, spare, room,
      small, dite_false, ite_false, Sum.elim_inr]
    refine ⟨trivial, fun _ => rfl, rfl, by intro h; contradiction, ?_⟩
    intro _ base
    simp only [Option.toList_some,List.map_cons,List.map_nil,Event.anchor,Buffer.required,spare,
      ite_false,List.cons.injEq,Event.refused.injEq]
    exact ⟨⟨trivial, by omega⟩,trivial⟩

private theorem remaining (x : Demand) (le : s ≤ t) :
    x.remaining s ≤ x.remaining t ∧ x.remaining t - x.remaining s ≤ t - s := by
  unfold Demand.remaining
  omega

private theorem same_path (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : SafeUntil (p.history sem observe a s) (t-s)) :
    p.run sem a t = p.run sem a s ∧
      Same s t (p.run sem a s).2.cells (p.history sem observe a t) (p.history sem observe a s) := by
  induction p generalizing s t with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => exact ⟨rfl, .fixed _ (by intros; rfl)⟩
  | prim op =>
    cases op
    case reserve w => exact reserve_same a w le ok
    case request w => exact reserve_same a.1 (min a.2.toNat w) le ok
    all_goals exact ⟨rfl, .fixed _ (by intros; rfl)⟩
  | seq x y ih ik =>
    rw [Prog.history, safe_append] at ok
    obtain ⟨rx,hx⟩ := ih a le ok.1
    obtain ⟨mono, width⟩ := remaining (x.run sem a s).2.cells le
    obtain ⟨ry,hy⟩ := ik _ mono (ok.2.mono width)
    simp only [Prog.run, Prog.history, Prog.thenRun, rx, ry]
    exact ⟨trivial, hx.append hy le⟩
  | first x ih =>
    obtain ⟨a,c⟩ := a
    obtain ⟨r,h⟩ := ih a le ok
    simp only [Prog.run, Prog.history, r]
    exact ⟨trivial, h⟩
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a le ok
    | inr b => exact ik b le ok
  | loop n body ih =>
    simp only [Prog.run, Prog.history] at *
    induction n generalizing a s t with
    | zero => exact ⟨rfl, .fixed _ (by intros; rfl)⟩
    | succ n hk =>
      rw [Prog.historyLoop, safe_append] at ok
      obtain ⟨rx,hx⟩ := ih a le ok.1
      obtain ⟨mono, width⟩ := remaining (body.run sem a s).2.cells le
      obtain ⟨ry,hy⟩ := hk _ mono (ok.2.mono width)
      simp only [Prog.iter, Prog.thenRun, Prog.historyLoop, rx, ry]
      exact ⟨trivial, hx.append hy le⟩
  | call body ih =>
    obtain ⟨r,h⟩ := ih a le ok
    simp only [Prog.run, Prog.history, r]
    exact ⟨trivial, h⟩

/-- Below the earliest possible change, the exact usage, result and
dropped buffers and spending match the run at the lower endpoint. -/
theorem interval_in (ch : Channel) (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : SafeUntil (p.history sem observe a s) (t-s)) :
    p.run sem a t = p.run sem a s ∧
      (p.history sem observe a t).filterMap ch.buffer? =
      (p.history sem observe a s).filterMap ch.buffer? ∧
    Ledger.report (p.history sem observe a t) = Ledger.report (p.history sem observe a s) := by
  obtain ⟨run, events⟩ := same_path p a le ok
  exact ⟨run, events.observations ch, by simp only [Ledger.report, events.charges]⟩

theorem interval (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : SafeUntil (p.history sem observe a s) (t-s)) :
    p.run sem a t = p.run sem a s ∧
      (p.history sem observe a t).filterMap Event.buffer? =
      (p.history sem observe a s).filterMap Event.buffer? ∧
    Ledger.report (p.history sem observe a t) = Ledger.report (p.history sem observe a s) :=
  interval_in .audit p a le ok

theorem interval_events (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : SafeUntil (p.history sem observe a s) (t-s))
    (paid : (p.run sem a s).2.cells.peak ≤ s) :
    (p.history sem observe a t).map (Event.anchor t) =
      (p.history sem observe a s).map (Event.anchor s) := by
  simpa only [Nat.add_sub_of_le le] using (same_path p a le ok).2.exact paid s

/-- Once no reservation refuses, the complete trace also stays unchanged. -/
theorem stable (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : Clear (p.history sem observe a s)) :
    p.run sem a t = p.run sem a s ∧
      p.history sem observe a t = p.history sem observe a s := by
  obtain ⟨run, events⟩ := same_path p a le (ok.safe _)
  exact ⟨run, events.clear ok⟩

theorem stable_trace (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : Clear (p.trace sem observe a s).2) :
    p.trace sem observe a t = p.trace sem observe a s := by
  rw [Prog.trace_eq] at ok
  obtain ⟨r,h⟩ := stable p a le ok
  rw [Prog.trace_eq, Prog.trace_eq, r, h]

/-- Clear history suffices to preserve an admitted run verbatim at all
larger cell allowances with the same opening credit and frame count. -/
theorem stable_admit (p : Prog Op α β) (a : α) (b : Budget) {r : β × Usage}
    (admitted : p.admit sem a b = some r) (ok : Clear (p.history sem observe a b.cells))
    {t : Nat} (le : b.cells ≤ t) :
    p.admit sem a { b with cells := t } = some r := by
  obtain ⟨same, fits⟩ := (Prog.admit_iff valid _ _ _ _).mp admitted
  exact (Prog.admit_iff valid _ _ _ _).mpr
    ⟨(stable p a le ok).1.trans same, fits.1, Nat.le_trans fits.2.1 le, fits.2.2⟩

/-- A sufficiently large pool exists for every finite body and input.
Give the prefix enough space for its own run and enough extra for the
suffix. Stability keeps the input to the suffix fixed. -/
private theorem poolSeq {γ : Type} (p : Prog Op α β) (q : Prog Op β γ)
    (hp : ∀ a, (∃ s, Clear (p.history sem observe a s)))
    (hq : ∀ b, (∃ s, Clear (q.history sem observe b s)))
    (a : α) : (∃ s, Clear ((p.seq q).history sem observe a s)) := by
  obtain ⟨s,cs⟩ := hp a
  let r := p.run sem a s
  obtain ⟨k,ck⟩ := hq r.1
  let n := s + (k + r.2.cells.peak)
  have unchanged := stable p a (show s ≤ n from Nat.le_add_right ..) cs
  have room : k ≤ r.2.cells.remaining n := by
    have valid : r.2.cells.Valid := (Prog.run_valid Store.valid p a s).2.1
    unfold Demand.Valid at valid
    unfold Demand.remaining n
    omega
  refine ⟨n,?_⟩
  rw [Prog.history,clear_append,unchanged.1,unchanged.2]
  exact ⟨cs,(stable q r.1 room ck).2.symm ▸ ck⟩

private theorem reserveClear (b : Buffer) (w : Nat) :
    Clear ((Prog.prim (.reserve w)).history sem observe b (b.required w)) := by
  obtain ⟨p,ok⟩ := (Buffer.ready_iff b w (b.required w)).mpr (Nat.le_refl _)
  simp only [Prog.history,observe,sem,ok]
  rfl

/-- Every finite program at a fixed input eventually reaches a history with no
allocator refusals. This statement needs no price or admission hypothesis. -/
theorem exists_clear {A B : Type} (p : Prog Op A B) (a : A) :
    (∃ s, Clear (p.history sem observe a s)) := by
  induction p with
  | seq x y hx hy => exact poolSeq x y hx hy a
  | first _ h => exact h a.1
  | call _ h => exact h a
  | branch x y hx hy => cases a with
    | inl a => exact hx a
    | inr b => exact hy b
  | loop n body h =>
    induction n generalizing a with
    | zero => exact ⟨0,rfl⟩
    | succ n ih => exact poolSeq body (.loop n body) h ih a
  | prim op =>
    cases op
    case reserve w => exact ⟨_,reserveClear a w⟩
    case request w => exact ⟨_,reserveClear a.1 (min a.2.toNat w)⟩
    all_goals exact ⟨0,rfl⟩
  | _ => exact ⟨0,rfl⟩

end Lorenz.Store
