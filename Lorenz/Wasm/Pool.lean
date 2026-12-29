import Lorenz.Scan
import Lorenz.Wasm.Receipt

/-!
# Specializing a linked Lorenz pool

A closed pool still has three open inputs. Specialize on the interval of
possible cell counts. Keep the step and frame gates symbolic in each row.
Split a denied region at its entry peak before transporting the trace.
`Table.cover` includes every representable input, including zero.
-/
namespace Lorenz.Wasm.Pool
open Store Verify

def top : Nat := 2^32

def budget (args : Env) : Budget := ⟨(args 0).toNat,(args 1).toNat,(args 2).toNat⟩

def reference (p : Program) (b : Budget) : Option Receipt :=
  (p.admit sem () b).map fun r => ⟨r.2,events p b.cells⟩

theorem reference_eq (p : Program) (b : Budget) :
    reference p b =
      if (p.run sem () b.cells).2.Fits b then
        some ⟨(p.run sem () b.cells).2,p.history sem observe () b.cells⟩
      else none := by
  rw [reference,events_eq]
  cases eq : p.admit sem () b with
  | some out =>
    obtain ⟨same,fits⟩ := (Prog.admit_iff Store.valid _ _ _ _).mp eq
    rw [same,ite_eq_left fits]
    rfl
  | none =>
    split
    · rename_i fits
      have bad := (Prog.admit_iff Store.valid p () b _).mpr ⟨rfl,fits⟩
      rw [eq] at bad
      contradiction
    · rfl

structure Row where
  lo : Nat
  hi : Nat
  ticket : Option Receipt
  deriving Repr

def Row.contains (r : Row) (c : Nat) := r.lo ≤ c ∧ c < r.hi

def Row.result (r : Row) (b : Budget) : Option Receipt := do
  let packet ← r.ticket
  if packet.charge.steps.peak ≤ b.steps ∧ packet.charge.frames.peak ≤ b.frames then
    some packet
  else none

def Row.Sound (r : Row) (p : Program) :=
  ∀ b : Budget, r.contains b.cells →
    (r.result b).map (Receipt.restore b.cells) = reference p b

structure Table (p : Program) (start : Nat) where
  rows : List Row
  valid : ∀ r ∈ rows, r.Sound p
  cover : ∀ t, start ≤ t → t < top → ∃ r ∈ rows, r.contains t

variable {p : Program} {s : Nat}

private def endAt (s : Nat) (es : List Event) : Nat :=
  match jump es with
  | none => top
  | some gap => min top (s + gap)

private theorem below {s t : Nat} {es : List Event} (lo : s ≤ t) (hi : t < endAt s es) :
    SafeUntil es (t-s) := by
  cases gap : jump es with
  | none => exact (jump_none gap).safe _
  | some d =>
    simp only [endAt,gap] at hi
    exact jump_some gap (by omega)

private def specialize (r : Evaluate.Receipt p () s) : Row :=
  let peak := r.out.2.cells.peak
  let stop := endAt s r.log
  if peak ≤ s then ⟨s,stop,some (Receipt.anchor s ⟨r.out.2,r.log⟩)⟩
  else ⟨s,min stop peak,none⟩

private theorem sound (r : Evaluate.Receipt p () s) : (specialize r).Sound p := by
  intro b mem
  have within : s ≤ b.cells ∧ b.cells < endAt s r.log := by
    simp only [specialize] at mem
    split at mem <;> simp only [Row.contains] at mem <;> omega
  have safe := below within.1 within.2
  rw [← r.exactLog] at safe
  have same := (interval p () within.1 safe).1.trans r.exactRun
  rw [reference_eq,same]
  simp only [specialize] at mem ⊢
  by_cases paid : r.out.2.cells.peak ≤ s
  · have full := interval_events p () within.1 safe (r.exactRun.symm ▸ paid)
    rw [r.exactLog] at full
    have align : Receipt.anchor b.cells ⟨r.out.2,p.history sem observe () b.cells⟩ =
        Receipt.anchor s ⟨r.out.2,r.log⟩ := by simp only [Receipt.anchor,full]
    simp only [paid, ite_true, Row.result,bind,Option.bind_some,← align,Usage.Fits,
      Nat.le_trans paid within.1,true_and]
    have charge (cells : Nat) (r : Receipt) : (r.anchor cells).charge = r.charge := rfl
    simp only [charge]
    split <;> simp
  · simp only [paid,ite_false,Row.contains] at mem
    have short : ¬r.out.2.cells.peak ≤ b.cells := by omega
    simp [paid,Row.result,Usage.Fits,short]

private theorem opens (r : Evaluate.Receipt p () s) : (specialize r).lo = s := by
  simp only [specialize]
  split <;> rfl

private def scan {s : Nat} (r : Evaluate.Receipt p () s) (again : Evaluate.Retry p s) (gas : Nat) :
    Except String (Table p s) := do
  let row := specialize r
  have ok := sound r
  if done : top ≤ row.hi then
    return ⟨[row],by simpa [row] using ok,fun t lo hi =>
      ⟨_,.head _,by rw [opens]; exact lo,Nat.lt_of_lt_of_le hi done⟩⟩
  else
    if le : s < row.hi then
      match gas with
      | 0 => throw "inconclusive: too many target storage intervals"
      | n+1 =>
        let next ← again row.hi (Nat.le_of_lt le) r.left
        let rest ← scan next (fun t h => again t (Nat.le_trans (Nat.le_of_lt le) h)) n
        return ⟨row :: rest.rows, by
          intro x mem
          rcases List.mem_cons.mp mem with rfl | member
          · exact ok
          · exact rest.valid x member, by
          intro t lo hi
          by_cases lt : t < row.hi
          · exact ⟨_,.head _,by rw [opens]; exact lo,lt⟩
          obtain ⟨x,mem,inside⟩ := rest.cover t (by omega) hi
          exact ⟨x,.tail _ mem,inside⟩⟩
    else throw "inconclusive: could not advance the storage partition"

/-- Share the same checker work allowance and prefix cache as `lorenz explore`. -/
def partition (p : Program) : Except String (Table p 0) := do
  let plan ← Evaluate.prepare p () 0 none Evaluate.allowance
  scan plan.first plan.again Evaluate.changes

end Lorenz.Wasm.Pool
