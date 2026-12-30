import Lorenz.Plugin.Lookup.Probe

/-!
# Recovering omitted and interrupted lookup replies

The producer has finished before the first lookup. A missing or
interrupted call ends the scan before any consumer can run. It is
therefore enough to observe a full table of values and cut the trace
at the first unavailable key. Changing a returned value is different.
-/
namespace Lorenz.Plugin.Lookup
open Scalar

/-- A snapshot may lose keys or interrupt a query, keeping every value
it still supplies. No assumption is made about which keys are queried. -/
def Subsnapshot (small large : Host) : Prop :=
  ∀ k v, small k = .found v → large k = .found v

private def interrupt (h : Host) : List Query → Option (List Query × Stop)
  | [] => none
  | q :: qs =>
    match h q.key with
    | .missing => some ([⟨q.key,.missing⟩],.missing)
    | .abort => some ([⟨q.key,.abort⟩],.abort)
    | .found _ => (interrupt h qs).map fun p => (q :: p.1,p.2)

private def Scan.restrict (r : Scan (List Word)) (h : Host) : Scan (List Word) :=
  match interrupt h r.queries with
  | none => r
  | some (qs,why) => ⟨qs,.stop why⟩

/-- A lost key interrupts publication and still spends a credit. If all
attempted queries succeed, the original publication stands. -/
def Receipt.restrict (r : Receipt) (h : Host) : Receipt :=
  match interrupt h r.queries with
  | none => r
  | some (qs,why) => stopped why qs

variable {small large : Host}

private theorem prepend_restrict (r : Scan (List Word)) (row : List Word)
    (k v : Word) (ok : small k = .found v) :
    ((r.prepend row).record ⟨k,.found v⟩).restrict small =
      ((r.restrict small).prepend row).record ⟨k,.found v⟩ := by
  rcases r with ⟨qs,ys|why⟩ <;> cases h : interrupt small qs <;>
    simp [Scan.restrict,Scan.record,Scan.prepend,interrupt,h,ok]

private theorem restrict_rows (s : Spec) (hs : Subsnapshot small large)
    (n : Nat) (xs : List Word) (calls : Nat) :
    (rows s large n xs calls).restrict small = rows s small n xs calls := by
  induction n generalizing xs calls with
  | zero => rfl
  | succ n ih =>
    cases calls with
    | zero => rfl
    | succ c =>
      cases eq : small (xs[s.key]?.getD 0) with
      | found v =>
        have agree := hs _ _ eq
        simp only [rows,eq,agree]
        rw [prepend_restrict _ _ _ _ eq,ih]
      | missing | abort =>
        cases was : large (xs[s.key]?.getD 0) <;> simp only [rows,eq,was,
          Scan.restrict,Scan.record,interrupt]

private theorem restrict_fill (s : Spec) (hs : Subsnapshot small large) (xs : List Word) (calls : Nat) :
    (fill s large xs calls).restrict small = fill s small xs calls := by
  unfold fill
  split
  · exact restrict_rows s hs _ _ _
  · rfl

private theorem restrict_after (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
    (args : List Word) (calls : Nat) (host : Delivery.Host) (r : Scan (List Word)) :
    (after ports c rs args calls host r).restrict small =
      after ports c rs args calls host (r.restrict small) := by
  rcases r with ⟨qs,ys|why⟩ <;> cases h : interrupt small qs <;>
    simp [after,Receipt.restrict,Scan.restrict,h,stopped,Scan.remaining]

theorem restrict_run (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
    (args : List Word) (b : Budget) (calls : Nat) (host : Delivery.Host)
    (hs : Subsnapshot small large) :
    (run s ports c rs args b calls large host).restrict small =
      run s ports c rs args b calls small host := by
  unfold run
  split
  · cases c with
    | last _ => rfl
    | more e t =>
      simp only [action]
      split
      · rfl
      · rw [restrict_after,restrict_fill _ hs]
  · rfl

variable (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
  (args : List Word) (t : Spec) (dest : Ports) (d : Pipeline)

/-- A single observation also predicts every subset of a table of
limits and every choice of interrupted keys. -/
theorem predict_subsnapshot (b : Budget) (calls : Nat) (host : Delivery.Host)
    (hs : Subsnapshot small large) :
    (predict (observation s ports c rs args large) b calls host).restrict small =
      run s ports c rs args b calls small host := by
  rw [predict_observation,restrict_run _ _ _ _ _ _ _ _ hs]

theorem subsnapshots_iff (snapshot : Host) :
    observation s ports c rs args snapshot = observation t dest d rs args snapshot ↔
      ∀ small, Subsnapshot small snapshot → ∀ b calls host,
        run s ports c rs args b calls small host = run t dest d rs args b calls small host := by
  constructor
  · intro eq h sub b calls host
    rw [← predict_subsnapshot _ _ _ _ _ _ _ _ sub,← predict_subsnapshot _ _ _ _ _ _ _ _ sub,eq]
  · intro all
    exact (observation_iff ..).mpr (all snapshot (fun _ _ h => h))

/-- To quantify over every deterministic lookup host on fixed inputs,
it suffices to consider all assignments of values. Missing and aborted
keys need no extra observations. Different returned values still do. -/
theorem total_tables_iff :
    (∀ values : Word → Word,
      observation s ports c rs args (fun k => .found (values k)) =
        observation t dest d rs args (fun k => .found (values k))) ↔
      ∀ snapshot b calls host,
        run s ports c rs args b calls snapshot host = run t dest d rs args b calls snapshot host := by
  constructor
  · intro all h
    let values := fun k => match h k with | .found v => v | _ => 0
    apply (subsnapshots_iff ..).mp (all values) h
    intro k v reply
    simp [values,reply]
  · intro all values
    exact (observation_iff ..).mpr (all _)

end Lorenz.Plugin.Lookup
