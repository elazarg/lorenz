import Lorenz.Stream.Sound
import Lorenz.WordFlow

/-!
# Widths for streams with delayed output

Some scans emit at most one word per visit but keep the first few words in
locals. A flush after the scan can then write several words at once. We track
the first visits with the existing word interval analysis. For short inputs
we evaluate the flush at each possible stopping point. For longer inputs we
use the structural bounds on every remaining visit and on the entire flush.

No sample input is chosen. Readers, word parameters and unavailable local
values are unknown. Each branch joins its two outcomes unless the word
analysis proves the condition for the entire input interval.
-/

namespace Lorenz.Stream.Width.Prefix

open Scalar Fact Static.Transfer

private abbrev Includes (m : Mark) (w : Word) := Holds (.atom 0) m (.atom w.toNat)

private def upper (m : Mark) := (ceiling m).getD largest

private theorem limits {m : Mark} {w : Word} (h : Includes m w) :
    (lower m).floor ≤ w.toNat ∧ w.toNat ≤ upper m := by
  refine ⟨Nat.le_trans (Amount.floor_le ..) (lower_ok h), ?_⟩
  unfold upper
  cases eq : ceiling m with
  | none => exact word_le _
  | some hi => exact ceiling_ok h eq

private def hull (a b : Mark) : Mark :=
  .atom (.lit (min (lower a).floor (lower b).floor)) [.lit (max (upper a) (upper b))]

private theorem hull_ok {a b : Mark} {w : Word} (h : Includes a w ∨ Includes b w) :
    Includes (hull a b) w := by
  simp [Includes, hull, Holds, Fact.Term.eval]
  rcases h with h | h <;> have := limits h <;> omega

private structure State where
  vars : Std.TreeMap String Mark := ∅
  peak : Nat := 0

namespace State

private def read (s : State) (k : String) := s.vars[k]?.getD .unknown

private def Tracks (s : State) (f : Frame) : Prop :=
  f.sink.high ≤ s.peak ∧ ∀ k, Includes (s.read k) (f.env k)

private def write (s : State) (k : String) (m : Mark) : State :=
  {s with vars := s.vars.insert k m}

/-- An absent name has no known bounds, so dropping a name found only
in the second map is safe. No path alternatives survive a join. -/
private def join (a b : State) : State :=
  ⟨a.vars.map (fun k m => hull m (b.read k)), max a.peak b.peak⟩

/-- Use the existing wrapping word semantics without evaluating helpers. -/
private def value (s : State) (e : Expr) : Mark :=
  match foldWord s.read 32 e with
  | some (m, _) => m
  | none => .unknown

variable {s t : State} {f : Frame}

private theorem value_ok (h : s.Tracks f) (e : Expr) :
    Includes (s.value e) (e.eval f.env) := by
  unfold value
  split
  · rename_i m left eq
    exact (foldWord_ok h.2 eq).1
  · trivial

private theorem join_ok (h : s.Tracks f ∨ t.Tracks f) : (s.join t).Tracks f := by
  constructor
  · simp only [join]
    rcases h with h | h <;> have := h.1 <;> omega
  intro k
  simp only [join, read, Std.TreeMap.getElem?_map]
  cases eq : s.vars[k]? with
  | none => trivial
  | some m =>
    apply hull_ok
    rcases h with h | h
    · exact Or.inl (by simpa [read, eq] using h.2 k)
    · exact Or.inr (h.2 k)

private theorem write_ok (h : s.Tracks f) (k : String) {m : Mark} {w : Word}
    (hm : Includes m w) : (s.write k m).Tracks (f.write k w) := by
  refine ⟨h.1, fun name => ?_⟩
  simp only [read, write, Std.TreeMap.getElem?_insert, Frame.env_write]
  by_cases eq : k = name
  · subst k
    simp [hm]
  · simpa [eq, Ne.symm eq, read] using h.2 name

private theorem initial (readers params : List String) (rs : Readers) (args : List Word) :
    Tracks {} (Frame.start readers params rs args) := by
  refine ⟨Nat.le_refl _, fun k => ?_⟩
  simp [read, Includes, Holds]

end State

/-- This analysis handles a single flat scan. Transfers never have to
account for a skipped continuation or a nested cursor. -/
private def plain : Block → Bool
  | .skip | .step (.assign ..) | .step (.emit _) | .step (.finish _) | .step (.update ..) => true
  | .seq a b | .branch (.cond _) a b => plain a && plain b
  | _ => false

private theorem plain_ok {b : Block} (h : plain b = true) (n : Nat) :
    b.exits = false ∧ (b.bound false).eval n = (b.bound false).eval 0 := by
  induction b with
  | skip => simp [Block.exits, Block.bound, Formula.lit, Formula.eval]
  | step a =>
    cases a <;> first | contradiction | simp [Block.exits, Block.bound, Formula.lit, Formula.eval]
  | seq a b ha hb =>
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp h
    simp [Block.exits, Block.bound, Formula.eval, (ha x).1, (hb y).1, (ha x).2, (hb y).2]
  | branch g a b ha hb =>
    cases g <;> try contradiction
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp h
    simp [Block.exits, Block.bound, Formula.eval, Formula.lit,
      (ha x).1, (hb y).1, (ha x).2, (hb y).2]
  | call | scan => contradiction

private def simulate : Block → State → State
  | .step (.assign k e), s => s.write k (s.value e)
  -- On a hit the old word can be arbitrary. Both paths set the hit flag.
  | .step (.update _ old _ hit), s =>
    (s.write old .unknown).write hit (.atom (.lit 0) [.lit 1])
  | .step (.emit _), s => {s with peak := s.peak + 1}
  | .seq a b, s => simulate b (simulate a s)
  | .branch (.cond e) a b, s =>
    match truth (s.value e) with
    | some true => simulate a s
    | some false => simulate b s
    | none => (simulate a s).join (simulate b s)
  | _, s => s

private theorem simulate_ok {b : Block} (flat : plain b = true) (rs : Readers)
    {s : State} {f : Frame} (h : s.Tracks f) (k : Nat) :
    (simulate b s).Tracks ((b.code rs).run sem f k).1 := by
  induction b generalizing s f k with
  | skip => exact h
  | step a =>
    cases a with
    | assign key e => exact State.write_ok h key (State.value_ok h e)
    | update index old value hit =>
      simp only [simulate, Block.code, Prog.run, sem, Act.apply]
      split
      · apply State.write_ok _ hit (by simp [Includes, Holds, Fact.Term.eval])
        refine ⟨h.1,fun name => ?_⟩
        simp only [State.read, State.write, Std.TreeMap.getElem?_insert]
        by_cases eq : old = name
        · subst old
          simp [Includes, Holds]
        · simpa [eq, State.read] using h.2 name
      · rename_i w _
        apply State.write_ok _ hit (by simp [Includes, Holds, Fact.Term.eval])
        exact State.write_ok h old (m := .unknown) (w := w) trivial
    | emit e =>
      exact ⟨Nat.max_le.mpr ⟨Nat.le.step h.1,
        Nat.succ_le_succ (Nat.le_trans f.sink.bounded h.1)⟩, h.2⟩
    | finish e =>
      exact ⟨by simpa [Block.code, Prog.run, sem, Act.apply, simulate] using h.1, h.2⟩
    | _ => contradiction
  | seq a b ha hb =>
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp flat
    rw [Block.code, (plain_ok x 0).1]
    exact hb y (ha x h k) (((a.code rs).run sem f k).2.cells.remaining k)
  | branch g a b ha hb =>
    cases g with
    | cond e =>
      obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp flat
      have left := ha x h ((Usage.tick (Test.cond e).cost).cells.remaining k)
      have right := hb y h ((Usage.tick (Test.cond e).cost).cells.remaining k)
      simp only [simulate, Block.code, Prog.run, Prog.thenRun, sem, Test.choose]
      cases eq : truth (s.value e) with
      | some v =>
        rw [truth_ok (State.value_ok h e) eq]
        cases v
        · exact right
        · exact left
      | none =>
        dsimp only
        split
        · exact State.join_ok (.inl left)
        · exact State.join_ok (.inr right)
    | _ => contradiction
  | call | scan => contradiction

/-- A separate state for each short input, followed by one upper bound
for all longer inputs. The linear tail counts only visits after the prefix. -/
private inductive Curve where
  | point (s : State) (next : Curve)
  | linear (rate base : Nat)

private def Curve.Tracks : Curve → Nat → Frame → Prop
  | .point s _, 0, f => s.Tracks f
  | .point _ next, n+1, f => next.Tracks n f
  | .linear rate base, n, f => f.sink.high ≤ base + n * rate

/-- Apply the flush separately at each short length. For all longer lengths
we may forget the locals and pay the full structural flush width. -/
private def Curve.append (b : Block) : Curve → Curve
  | .point s q => .point (simulate b s) (q.append b)
  | .linear rate base => .linear rate (base + (b.bound false).eval 0)

variable {b : Block} {rs : Readers} {n : Nat} {f : Frame} {s : State} {q : Curve}

private theorem Curve.append_ok (flat : plain b = true) (hr : ∀ xs ∈ rs, xs.length ≤ n)
    {visits : Nat} (h : q.Tracks visits f) (k : Nat) :
    (q.append b).Tracks visits ((b.code rs).run sem f k).1 := by
  induction q generalizing visits with
  | point t q ih =>
    cases visits with
    | zero => exact simulate_ok flat rs h k
    | succ => exact ih h
  | linear rate base =>
    have cost := (b.valid rs n hr f k).2
    rw [(plain_ok flat n).2] at cost
    simp only [append, Tracks] at h ⊢
    omega

/-- Advancing an input reader overwrites its binder with an arbitrary word. -/
private theorem advance_ok (i : Nat) (x : String) (h : s.Tracks f) :
    (s.write x .unknown).Tracks ((Scan.each i x).advance f) := by
  unfold Scan.advance
  split
  · exact State.write_ok (s := s) (f := {f with cursors := _}) h x (by trivial)
  · refine ⟨h.1, fun key => ?_⟩
    simp only [State.read, State.write, Std.TreeMap.getElem?_insert]
    by_cases eq : x = key
    · subst x
      simp [Includes, Holds]
    · simpa [eq, State.read] using h.2 key

private def visits (x : String) (body : Block) : Nat → State → Curve
  | 0, a => .linear ((body.bound false).eval 0) a.peak
  | k+1, a => .point a (visits x body k (simulate body (a.write x .unknown)))

private def iteration (rs : Readers) (i : Nat) (x : String) (body : Block) : Code :=
  .seq (.prim (.step (.advance (.each i x)))) (body.code rs)

/-- After the bounded prefix, the structural bound covers an arbitrary
number of further visits, without hypotheses on the control variables. -/
private theorem visits_ok (flat : plain b = true) (hr : ∀ xs ∈ rs, xs.length ≤ n)
    (i : Nat) (x : String) (limit len : Nat) (h : s.Tracks f) (k : Nat) :
    (visits x b limit s).Tracks len ((Prog.loop len (iteration rs i x b)).run sem f k).1 := by
  induction limit generalizing len s f k with
  | zero =>
    have count := (((Valid.step (.advance (.each i x))).seq (b.valid rs n hr)).loop len f k).2
    simp only [Act.count, Nat.zero_add, (plain_ok flat n).2] at count
    exact Nat.le_trans count (Nat.add_le_add_right h.1 _)
  | succ limit ih =>
    cases len with
    | zero => exact h
    | succ len =>
      have step : (simulate b (s.write x .unknown)).Tracks
          ((iteration rs i x b).run sem f k).1 :=
        simulate_ok flat rs (advance_ok i x h)
          ((Usage.tick (Act.advance (.each i x)).cost).cells.remaining k)
      exact ih len step (((iteration rs i x b).run sem f k).2.cells.remaining k)

private theorem Curve.leave_ok {len : Nat} (h : q.Tracks len f) :
    q.Tracks len (Act.leave.apply f) := by
  induction q generalizing len with
  | point t q ih =>
    cases len with
    | zero => exact h
    | succ => exact ih h
  | linear => exact h

private theorem scan_ok (flat : plain b = true) (hr : ∀ xs ∈ rs, xs.length ≤ n)
    (i : Nat) (x : String) (limit : Nat) (h : s.Tracks f) (k : Nat) :
    (visits x b limit s).Tracks ((Scan.each i x).visits rs)
      (((Block.scan (.each i x) b).code rs).run sem f k).1 := by
  let enter := Act.enter ((Scan.each i x).inputs rs)
  have init : s.Tracks (enter.apply f) := h
  have loop := visits_ok flat hr i x limit ((Scan.each i x).visits rs) init
    ((Usage.tick enter.cost).cells.remaining k)
  rw [Block.code, (plain_ok flat n).1]
  exact Curve.leave_ok loop

/-- Before the scan there is one state. Once the scan is seen, every
following block extends both the short cases and the linear tail. -/
private inductive Phase where
  | before (s : State)
  | after (reader : Nat) (q : Curve)

private def Phase.Tracks (rs : Readers) (f : Frame) : Phase → Prop
  | .before s => s.Tracks f
  | .after i q => q.Tracks ((Scan.each i "").visits rs) f

private def Phase.append (b : Block) : Phase → Phase
  | .before s => .before (simulate b s)
  | .after i q => .after i (q.append b)

private theorem Phase.append_ok (flat : plain b = true) (hr : ∀ xs ∈ rs, xs.length ≤ n)
    {p : Phase} (h : p.Tracks rs f) (k : Nat) :
    (p.append b).Tracks rs ((b.code rs).run sem f k).1 := by
  cases p with
  | before => exact simulate_ok flat rs h k
  | after => exact Curve.append_ok flat hr h k

private def prepare : Block → Phase → Option Phase
  | .seq a b, p => (prepare a p).bind (prepare b)
  | .scan scan body, p =>
    match scan, p with
    | .each i x, .before s =>
      if plain body then some (.after i (visits x body 4 s)) else none
    | _, _ => none
  | b, p => if plain b then some (p.append b) else none

private theorem prepare_ok {p r : Phase} (eq : prepare b p = some r)
    (hr : ∀ xs ∈ rs, xs.length ≤ n) (h : p.Tracks rs f) (k : Nat) :
    b.exits = false ∧ r.Tracks rs ((b.code rs).run sem f k).1 := by
  induction b generalizing p r f k with
  | seq a b ha hb =>
    obtain ⟨mid, left, right⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨live, next⟩ := ha left h k
    obtain ⟨rest, done⟩ := hb right next (((a.code rs).run sem f k).2.cells.remaining k)
    rw [Block.exits, Block.code, live, rest]
    exact ⟨rfl, done⟩
  | scan scan body =>
    cases scan <;> cases p <;> simp only [prepare] at eq <;> try contradiction
    split at eq <;> try contradiction
    rename_i flat
    cases eq
    exact ⟨rfl, scan_ok flat hr _ _ 4 h k⟩
  | call => contradiction
  | skip | step _ | branch _ _ _ =>
    simp only [prepare] at eq
    split at eq <;> try contradiction
    rename_i flat
    cases eq
    exact ⟨(plain_ok flat n).1, Phase.append_ok flat hr h k⟩

/-- The inferred width is `rate * n + base`. Entry `j` of `peaks` is the
bound at exactly `j` visits. Its last element starts the structural tail. -/
structure Estimate where
  rate : Nat
  base : Nat
  peaks : List Nat
  deriving Repr

def Estimate.bound (e : Estimate) := (Formula.affine e.rate e.base).bound

/-- Moving the origin back one visit pays one more unit of the rate.
The intercept must also cover immediate termination at this point. -/
private def Curve.estimate : Curve → Estimate
  | .linear rate base => ⟨rate, base, [base]⟩
  | .point s q =>
    let t := q.estimate
    ⟨t.rate, max s.peak (t.base - t.rate), s.peak :: t.peaks⟩

private theorem Curve.estimate_ok {len : Nat} (h : q.Tracks len f) :
    f.sink.high ≤ q.estimate.rate * len + q.estimate.base := by
  induction q generalizing len with
  | linear rate base =>
    simpa [Tracks, estimate, Nat.add_comm, Nat.mul_comm] using h
  | point s q ih =>
    cases len with
    | zero =>
      simp only [estimate, Nat.mul_zero, Nat.zero_add]
      exact Nat.le_trans (show s.Tracks f from h).1 (Nat.le_max_left ..)
    | succ len =>
      have := ih (len := len) h
      simp only [estimate, Nat.mul_succ]
      omega

/-- Analyze at most 512 block nodes, four initial visits and 32 nodes
per word expression. The supported shape has one `each` scan over any
reader index, with no other scans, probes or breaks. Unsupported control
flow or an oversized block yields no estimate. -/
def estimate? (body : Block) : Option Estimate :=
  if (body.spend 512).isNone then none else
    match prepare body (.before {}) with
    | some (.after _ curve) => some curve.estimate
    | _ => none

/-- Valid on every reader list and every word argument list. In particular,
the guarantee includes inputs that cause validation to fail. -/
theorem sound {e : Estimate} (ok : estimate? b = some e)
    (readers params : List String) (rs : Readers) (args : List Word) (n : Nat)
    (hr : ∀ xs ∈ rs, xs.length ≤ n) :
    ((b.code rs).run sem (Frame.start readers params rs args) 0).1.sink.high ≤ e.bound.eval n := by
  unfold estimate? at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i i curve found
  cases ok
  have run := (prepare_ok found hr (State.initial readers params rs args) 0).2
  have size : (Scan.each i "").visits rs ≤ n := length_readAt rs i n hr
  rw [Estimate.bound, Formula.bound_eval, Formula.eval]
  exact Nat.le_trans (Curve.estimate_ok (q := curve) run)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)

end Lorenz.Stream.Width.Prefix
