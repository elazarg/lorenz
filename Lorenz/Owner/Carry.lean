import Lorenz.Owner
import Lorenz.Conservation

/-!
# Sharing one grant across owning calls

The next receipt already counts every live owner. Give it the same
total cell budget and the remaining steps and frames. The combined cell
peak is the larger of the two peaks. The last receipt gives the final occupancy.
-/
namespace Lorenz.Owner
open Store Static

/-- The cells already committed when a continuation accepts its inputs.
No time or frame charge is repeated at a handoff. -/
def occupancy (cells : Nat) : Usage := ⟨.zero,.ofGate cells 0,.zero⟩

theorem occupancy_add (a b : Nat) :
    occupancy (a + b) = (occupancy a).seq (occupancy b) := by
  simp [occupancy,Usage.seq,Demand.seq,Demand.ofGate,Demand.zero]
  omega

theorem occupancy_buffer (a : Buffer) : occupancy a.cells = hold a.cap := by
  rw [Buffer.cells,Nat.add_comm]
  rfl

theorem occupancy_pair {α β : Type} (i : Account α) (j : Account β) (x : α) (y : β) :
    occupancy ((pair i j).cells (x,y)) = (occupancy (i.cells x)).seq (occupancy (j.cells y)) :=
  occupancy_add ..

def regrant (b : Budget) (u : Usage) : Budget :=
  { u.remaining b with cells := b.cells }

def compose (u v : Usage) : Usage :=
  ⟨u.steps.seq v.steps, ⟨max u.cells.peak v.cells.peak, v.cells.net⟩, u.frames.seq v.frames⟩

theorem compose_assoc (u v w : Usage) : compose (compose u v) w = compose u (compose v w) := by
  simp only [compose, Demand.seq_assoc, Nat.max_assoc]

variable {u v before : Usage} {b : Budget} {capacity : Nat}

theorem compose_valid (left : u.Valid) (right : v.Valid) : (compose u v).Valid :=
  ⟨left.1.seq right.1, Int.le_trans right.2.1 (Int.ofNat_le.mpr (Nat.le_max_right ..)),
    left.2.2.seq right.2.2⟩

theorem compose_fits (ok : u.Valid) (v : Usage) (b : Budget) :
    (compose u v).Fits b ↔ u.Fits b ∧ v.Fits (regrant b u) := by
  simp only [compose, Usage.Fits, regrant, Usage.remaining, Demand.seq_fits ok.1,
    Demand.seq_fits ok.2.2, Nat.max_le]
  omega

theorem compose_remaining (ok : u.Valid) (paid : (compose u v).Fits b) :
    (compose u v).remaining b = v.remaining (regrant b u) := by
  simp only [compose, regrant, Usage.remaining, Demand.remaining_seq ok.1 paid.1,
    Demand.remaining_seq ok.2.2 paid.2.2]
  rfl

theorem compose_occupancy {n : Nat} (live : u.cells.net = ↑n) (v : Usage) :
    compose u ((occupancy n).seq v) = u.seq v := by
  simp [compose, Usage.seq, occupancy, Demand.seq, Demand.zero, Demand.ofGate, live]
  omega

theorem compose_hold (live : u.cells.net = ↑(capacity + 1)) (v : Usage) :
    compose u ((hold capacity).seq v) = u.seq v :=
  compose_occupancy live v

theorem Origin.occupied (o : Origin) (a : Buffer) (bound : a.spare ≤ o.bound) :
    (o.prior a.data.length a.spare).cells.net = a.cells := by
  have fits := a.fits
  cases o <;> simp [Origin.prior, Origin.bound, stage, hold, Demand.ofGate,
    Buffer.spare, Buffer.cells] at * <;> omega

variable {α β γ : Type} {i : Account α} {j : Account β}
    {p : Prog Op α β} {x : α} {y : β}

private theorem funded_parts (ok : before.Valid) (first : funded p before x b = some (y,u)) :
    ∃ w, p.run sem x (before.remaining b).cells = (y,w) ∧
      u = before.seq w ∧ u.Valid ∧ u.Fits b := by
  cases run : p.run sem x (before.remaining b).cells with
  | mk a w =>
    have valid := Prog.run_valid Store.valid p x (before.remaining b).cells
    rw [run] at valid
    rw [funded_of_run _ _ _ _ ok run] at first
    split at first <;> cases first
    exact ⟨w,rfl,rfl,ok.seq valid,by assumption⟩

theorem funded_balance (shape : Shape i j p) (ok : before.Valid)
    (initial : before.cells.net = i.cells x) (first : funded p before x b = some (y,u)) :
    u.Valid ∧ u.Fits b ∧ u.cells.net = j.cells y ∧ u.frames.net = before.frames.net := by
  obtain ⟨w,run,rfl,valid,paid⟩ := funded_parts ok first
  have h := shape.balanced x (before.remaining b).cells
  rw [run] at h
  exact ⟨valid,paid,by simpa only [Usage.seq,Demand.seq,initial] using h.1,
    by simp only [Usage.seq,Demand.seq,show w.frames.net = 0 from h.2.1,Int.add_zero]⟩

/-- An admitted prefix can serve as the initial gate of any continuation. -/
theorem funded_seq (ok : before.Valid) (first : funded p before x b = some (y,u))
    (q : Prog Op β γ) : funded (p.seq q) before x b = funded q u y b := by
  obtain ⟨w,run,rfl,valid,paid⟩ := funded_parts ok first
  cases next : q.run sem y ((before.seq w).remaining b).cells with
  | mk z t =>
    have both : (p.seq q).run sem x (before.remaining b).cells = (z,w.seq t) := by
      rw [Usage.remaining_seq ok paid] at next
      rw [Prog.run,run]
      simp only [Prog.thenRun,Usage.remaining] at next ⊢
      rw [next]
    rw [funded_of_run _ _ _ _ ok both, funded_of_run _ _ _ _ valid next]
    simp only [Usage.seq_assoc]

/-- A continuation can also take new scalar arguments. Only the live
footprint is needed to convert the prior receipt into a total grant. -/
theorem rebase_at {n : Nat} (valid : u.Valid) (paid : u.Fits b) (live : u.cells.net = ↑n)
    (q : Prog Op β γ) (y : β) :
    funded q u y b =
      (funded q (occupancy n) y (regrant b u)).map fun r => (r.1, compose u r.2) := by
  have fit : (occupancy n).Fits (regrant b u) := by
    refine ⟨Nat.zero_le _,?_,Nat.zero_le _⟩
    change n ≤ b.cells
    have peak := paid.2.1
    have net := valid.2.1
    unfold Demand.Valid at net
    omega
  have rest : (occupancy n).remaining (regrant b u) = u.remaining b := by
    simp [occupancy,Demand.ofGate,Demand.zero,regrant,Usage.remaining,Demand.remaining,live]
    omega
  simp only [funded,paid,fit,ite_true,rest,Option.map_map,Function.comp_def,compose_occupancy live]

theorem rebase (valid : u.Valid) (paid : u.Fits b) (live : u.cells.net = ↑(capacity + 1))
    (q : Prog Op β γ) (y : β) :
    funded q u y b =
      (funded q (hold capacity) y (regrant b u)).map fun r => (r.1, compose u r.2) :=
  rebase_at valid paid live q y

/-- The result account determines the entire live footprint. This works
for empty results, products of owners and a branch selected at run time. -/
theorem carry_all (shape : Shape i j p) (ok : before.Valid)
    (initial : before.cells.net = i.cells x) (first : funded p before x b = some (y,u))
    (q : Prog Op β γ) :
    funded (p.seq q) before x b =
      (funded q (occupancy (j.cells y)) y (regrant b u)).map fun r => (r.1, compose u r.2) := by
  obtain ⟨valid,paid,live,_⟩ := funded_balance shape ok initial first
  exact (funded_seq ok first q).trans (rebase_at valid paid live q y)

/-- Resuming on the returned owner agrees with typed sequencing, including
denial of the next call. A right return can still carry a changed buffer. -/
theorem carry (shape : Shape i j p) (ok : before.Valid)
    (initial : before.cells.net = i.cells x) (first : funded p before x b = some (y,u))
    (owner : j.cells y = capacity + 1) (q : Prog Op β γ) :
    funded (p.seq q) before x b =
      (funded q (hold capacity) y (regrant b u)).map fun r => (r.1, compose u r.2) := by
  rw [carry_all shape ok initial first,owner]
  rfl

/-- Frame the next procedure's scalar arguments past the first call. -/
theorem carry_with {δ : Type} (shape : Shape i j p) (ok : before.Valid)
    (initial : before.cells.net = i.cells x) (first : funded p before x b = some (y,u))
    (owner : j.cells y = capacity + 1) (args : δ) (q : Prog Op (β × δ) γ) :
    funded (p.first.seq q) before (x,args) b =
      (funded q (hold capacity) (y,args) (regrant b u)).map fun r => (r.1, compose u r.2) := by
  have framed : funded p.first before (x,args) b = some ((y,args),u) := by
    obtain ⟨w,run,rfl,_,paid⟩ := funded_parts ok first
    have pair : Prog.run sem p.first (x,args) (before.remaining b).cells = ((y,args),w) := by
      simp only [Prog.run,run]
    exact (funded_of_run _ _ _ _ ok pair).trans (ite_eq_left paid)
  exact carry (x := (x,args)) (shape.first (k := free δ)) ok initial framed owner q

end Lorenz.Owner
