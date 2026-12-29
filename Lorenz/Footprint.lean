import Lorenz.Cut
import Lorenz.Borrow

/-!
# Physical cells along the executed path

On a run whose cell peak fits, each intermediate wire and the remaining
free cells share a single bound. This also bounds every primitive input,
including those inside calls, loops and just one arm of a branch.

The observer below is for proofs. It records the typed inputs of edits
without changing execution, pricing or the public trace.
-/

namespace Lorenz.Static
open Store

variable {α β E : Type} {i : Account α} {j : Account β}

/-- Lift a bound on a single observation to every event in a paid run.
Framing leaves the sibling's cells unavailable to the focused program. -/
theorem Shape.history_cells {p : Prog Op α β} (h : Shape i j p)
    (watch : Observer Op E) (size : E → Nat)
    (bound : ∀ {A B : Type} (op : Op A B) (x : A) (n : Nat) (e : E),
      (sem op x n).2.cells.peak ≤ n → watch op x n (sem op x n) = some e →
      size e ≤ (inputSize op).cells x + n)
    (a : α) (s : Nat) (paid : (p.run sem a s).2.cells.peak ≤ s) :
    ∀ e ∈ p.history sem watch a s, size e ≤ i.cells a + s := by
  intro e seen
  obtain ⟨c,ok,eq⟩ := h.cut a s watch seen
  obtain ⟨funded,balance⟩ := ok.cells paid
  refine Nat.le_trans (bound c.op c.input c.free e funded eq) ?_
  simp only [Cut.owned,Account.totals] at balance
  omega

/-- A pending owner includes the promised suffix in its logical size.
The reservation already has space for this suffix. -/
theorem Kind.size_le_cells (k : Kind) (v : k.denote) :
    k.measure.size v ≤ k.measure.cells v := by
  induction k with
  | buffer => exact Nat.le_trans v.fits (Nat.le_add_left ..)
  | pending => exact Nat.le_trans v.room (Nat.le_add_left ..)
  | pair _ _ ih ik => exact Nat.add_le_add (ih v.1) (ik v.2)
  | sum _ _ ih ik => cases v with
    | inl x => exact ih x
    | inr y => exact ik y
  | sealed _ _ ih => exact ih v
  | _ => exact Nat.zero_le _

/-- All first-class buffers, including those owned by pending writes.
A writer is a function. Nothing here inspects function closures. -/
def Kind.buffers : (k : Kind) → k.denote → List Buffer
  | .buffer, b => [b]
  | .pending, p => [p.buf]
  | .pair l r, (x,y) => l.buffers x ++ r.buffers y
  | .sum l _, .inl x => l.buffers x
  | .sum _ r, .inr y => r.buffers y
  | .sealed _ k, v => k.buffers v
  | _, _ => []

theorem Kind.buffer_cells (k : Kind) (v : k.denote) :
    ∀ b ∈ k.buffers v, b.cells ≤ k.measure.cells v := by
  induction k with
  | buffer | pending =>
    intro b seen
    obtain rfl := List.mem_singleton.mp seen
    exact Nat.le_refl _
  | pair _ _ ih ik =>
    intro b seen
    rcases List.mem_append.mp seen with left | right
    · exact Nat.le_trans (ih v.1 b left) (Nat.le_add_right ..)
    · exact Nat.le_trans (ik v.2 b right) (Nat.le_add_left ..)
  | sum _ _ ih ik => cases v with
    | inl x => exact ih x
    | inr y => exact ik y
  | sealed _ _ ih => exact ih v
  | _ => simp [buffers]

end Lorenz.Static

namespace Lorenz.Store
open Static

/-- Keep the whole input together so that the same bound applies to
a loan's primary array and every reader, even with repeated aliases. -/
structure EditInput where
  kind : Kind
  value : kind.denote

def observeEdits : Observer Op EditInput
  | _, _, .edit (a := k) _, v, _, _ => some ⟨k,v⟩
  | _, _, _, _, _, _ => none

def editInputs {α β} (p : Prog Op α β) (a : α) (s : Nat) :=
  p.history sem observeEdits a s

def editBuffers {α β} (p : Prog Op α β) (a : α) (s : Nat) :=
  (editInputs p a s).flatMap fun x => x.kind.buffers x.value

end Lorenz.Store

namespace Lorenz.Static
open Store

variable {α β : Type} {i : Account α} {j : Account β} {p : Prog Op α β}
  {a : α} {s : Nat}

theorem Shape.edit_cells (h : Shape i j p) (paid : (p.run sem a s).2.cells.peak ≤ s)
    {x : EditInput} (seen : x ∈ editInputs p a s) :
    x.kind.measure.cells x.value ≤ i.cells a + s := by
  refine h.history_cells observeEdits (fun x => x.kind.measure.cells x.value) ?_ a s paid x seen
  intro A B op v n e _ event
  cases op <;> cases event
  exact Nat.le_add_right ..

theorem Shape.edit_buffer_cells (h : Shape i j p) (paid : (p.run sem a s).2.cells.peak ≤ s)
    {b : Buffer} (seen : b ∈ editBuffers p a s) : b.cells ≤ i.cells a + s := by
  obtain ⟨x, event, member⟩ := List.mem_flatMap.mp seen
  exact Nat.le_trans (x.kind.buffer_cells x.value b member) (h.edit_cells paid event)

/-- The header occupies a cell as well, so even a pool of exactly
`2^32` cells cannot hold an array of that length. -/
theorem Shape.edit_length (h : Shape i j p) (paid : (p.run sem a s).2.cells.peak ≤ s)
    (small : i.cells a + s ≤ 2^32) {b : Buffer} (seen : b ∈ editBuffers p a s) :
    b.data.length < 2^32 := by
  have le := Nat.le_trans (h.edit_buffer_cells paid seen) small
  have := b.fits
  unfold Buffer.cells at le
  omega

theorem Block.admitted_edit_length (p : Block unitSize unitSize) {budget : Budget}
    {r : Unit × Usage} (ok : p.code.admit sem () budget = some r)
    (small : budget.cells ≤ 2^32) {b : Buffer} (seen : b ∈ editBuffers p.code () budget.cells) :
    b.data.length < 2^32 := by
  obtain ⟨rfl, fits⟩ := (Prog.admit_iff Store.valid _ _ _ _).mp ok
  exact p.shape.edit_length fits.2.1 (by simpa [unitSize] using small) seen

open Named in
/-- A loan first stages its scalar arguments on the primary owner and
the reader context. The subsequent call receives this same pair. -/
theorem Shape.loan_lengths (h : Shape i j p) (paid : (p.run sem a s).2.cells.peak ≤ s)
    (small : i.cells a + s ≤ 2^32) {f : Loan.Func} {xs : Fields} {key : String}
    {rs : List (Reader ((key,.buffer)::xs))} {args : Scalar.Args}
    {b : Buffer} {v : Value xs} {t : Nat}
    (seen : editInputs (loan f xs key rs args).code (b,v) t ⊆ editInputs p a s) :
    ∀ ys ∈ b.data :: inputs rs (b,v), ys.length < 2^32 := by
  have staged : (⟨Packet xs,(b,v)⟩ : EditInput) ∈
      editInputs (loan f xs key rs args).code (b,v) t := List.mem_cons_self
  have le := Nat.le_trans (h.edit_cells paid (seen staged)) small
  change 1 + b.cap + (layout xs).measure.cells v ≤ 2^32 at le
  have logical := (layout xs).size_le_cells v
  have := b.fits
  intro ys member
  rcases List.mem_cons.mp member with rfl | reader
  · omega
  · have limit := inputs_bound rs (b,v) ys reader
    change ys.length ≤ b.data.length + (layout xs).measure.size v at limit
    omega

/-- Audit and publication both report buffers just before release. -/
theorem Shape.observation_cells {p : Prog Op Unit Unit} (h : Shape unitSize unitSize p)
    (paid : (p.run sem () s).2.cells.peak ≤ s)
    {ch : Channel} {b : Buffer} (seen : b ∈ observations ch p s) : b.cells ≤ s := by
  rw [observations_eq] at seen
  obtain ⟨e, event, out⟩ := List.mem_filterMap.mp seen
  let size := fun e => ((ch.buffer? e).map Buffer.cells).getD 0
  have bound : ∀ {A B : Type} (op : Op A B) (v : A) (n : Nat) (r : B × Usage) (ev : Event),
      observe op v n r = some ev → size ev ≤ (inputSize op).cells v + n := by
    intro A B op v n r ev eq
    cases op <;> cases eq
    case request | reserve => cases r.1 <;> cases ch <;> exact Nat.zero_le _
    all_goals cases ch <;> first | exact Nat.zero_le _ | exact Nat.le_add_right ..
  have le := h.history_cells observe size
    (fun op v n ev _ => bound op v n _ ev) () s paid e event
  simpa [size, out, unitSize] using le

end Lorenz.Static
