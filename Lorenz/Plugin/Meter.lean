import Lorenz.Plugin.Code
import Lorenz.Stream.Index

/-!
# WebAssembly costs for plugin statements

A statement leaves the value stack unchanged. A scan pays four instructions
for the cursor and the two labels, then four for the first exit test. Each
visit pays five for the load into the binding. Continuing pays five for the
back edge and four for the next test. A break pays just its own branch and
skips both the back edge and that test. Delimiters are free.
Both arms of a checkpoint use one local.get and one local.set.
A probe checks its index once. Only a hit loads and binds a word.
-/
namespace Lorenz.Plugin

open Wasm

/-- Sequence two statement blocks that both preserve stack height. -/
def appendCost (a b : Cost) : Cost :=
  ⟨a.ops + b.ops, max a.stack b.stack, max a.control b.control⟩

/-- Save the index with local.tee, fetch the length and compare unsigned.
The branch accounts for the if instruction. -/
def probeTest (c : Cost) : Cost := ⟨c.ops + 3, max 2 c.stack, c.control⟩

/-- Reload and shift the saved index, load the word and bind it. -/
def probeHit (c : Cost) : Cost := appendCost ⟨5,2,0⟩ c

/-- Keep the address on the stack while evaluating the stored value.
Address arithmetic costs three instructions, the store and increment five. -/
private def emitCost (e : Cost) : Cost :=
  ⟨e.ops + 8, max 2 (1 + e.stack), e.control⟩

private def scanCost (n : Nat) (b : Cost) : Cost :=
  ⟨8 + n * (14 + b.ops), max 2 b.stack, b.control + 2⟩

/-- The longest reader bounds every scan, including nested scans. -/
def Code.cost (n : Nat) : Code → Cost
  | .skip => ⟨0,0,0⟩
  | .stop => ⟨1,0,0⟩
  | .set _ e => e.cost.unary
  | .emit e => emitCost e.cost
  | .finish e => e.cost.enter ⟨2,1,0⟩
  | .seq a b => appendCost (a.cost n) (b.cost n)
  | .branch t y z => t.cost.branch (y.cost n) (z.cost n)
  | .probe _ _ e y z => (probeTest e.cost).branch (probeHit (y.cost n)) (z.cost n)
  | .scan _ _ b => scanCost n (b.cost n)

/-- The accumulated cost includes the exit test before this visit.
Only the scan that observes a break resets the flag. -/
def meterVisits (i : Nat) (body : State → Option State × Cost) :
    List Word → State → Cost → Option State × Cost
  | [], s, c => (some s, c)
  | x :: xs, s, c =>
    let r := body (s.write i x)
    let done := appendCost c ⟨5 + r.2.ops, r.2.stack, r.2.control + 2⟩
    match r.1 with
    | none => (none, done)
    | some t =>
      if t.stopped then (some {t with stopped := false}, done)
      else meterVisits i body xs t (appendCost c ⟨14 + r.2.ops, r.2.stack, r.2.control + 2⟩)

/-- Carry the evaluated state and cost together so sequences and scans
never have to re-evaluate a prefix to find the next environment. -/
def Code.meterWith (rs : Stream.Readers) (load : Nat → Nat → Option Word) : Code → State → Option State × Cost
  | .skip, s => (some s, ⟨0,0,0⟩)
  | .stop, s => (some {s with stopped := true}, ⟨1,0,0⟩)
  | .set i e, s => ((Code.set i e).eval rs s, (e.spent s.env).unary)
  | .emit e, s => ((Code.emit e).eval rs s, emitCost (e.spent s.env))
  | .finish e, s => ((Code.finish e).eval rs s, (e.spent s.env).enter ⟨2,1,0⟩)
  | .seq a b, s =>
    let r := meterWith rs load a s
    match r.1 with
    | none => r
    | some t =>
      if t.stopped then r else
        let u := meterWith rs load b t
        (u.1, appendCost r.2 u.2)
  | .branch t y z, s =>
    let c := t.spent s.env
    match t.eval s.env with
    | none => (none, c)
    | some w =>
      let r := if w = 0 then meterWith rs load z s else meterWith rs load y s
      (r.1, c.enter r.2)
  | .probe reader i e y z, s =>
    let c := e.spent s.env
    match e.eval s.env with
    | none => (none, c)
    | some k =>
      match load reader k.toNat with
      | some v =>
        let r := meterWith rs load y (s.write i v)
        (r.1, (probeTest c).enter (probeHit r.2))
      | none =>
        let r := meterWith rs load z s
        (r.1, (probeTest c).enter r.2)
  | .scan reader i b, s => meterVisits i (meterWith rs load b) (Stream.readAt rs reader) s ⟨8,2,2⟩

/-- The logical meter reads the same lists as the reference interpreter. -/
def Code.meter (rs : Stream.Readers) : Code → State → Option State × Cost :=
  meterWith rs (fun i k => (Stream.readAt rs i)[k]?)

/-- The executable meter shares a lazily built table with each recursive
call, including every visit of every scan. -/
private def Code.cachedMeter (rs : Stream.Readers) : Code → State → Option State × Cost :=
  meterWith rs (Stream.cached rs).get

@[csimp] theorem Code.cachedMeter_eq : @Code.meter = @Code.cachedMeter := by
  funext rs
  unfold meter cachedMeter
  rw [(Stream.cached rs).spec]

/-- Path cost for nontrapping evaluation from `s`. -/
def Code.spent (rs : Stream.Readers) (p : Code) (s : State) : Cost := (p.meter rs s).2

private theorem visits_state (i : Nat) (body : State → Option State × Cost) (ys : List Word)
    (s : State) (c : Cost) :
    (meterVisits i body ys s c).1 = visits i (fun t => (body t).1) ys s := by
  induction ys generalizing s c with
  | nil => rfl
  | cons x xs ih =>
    simp only [meterVisits, visits]
    cases h : (body (s.write i x)).1 with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      split
      · rfl
      · exact ih _ _

theorem Code.meter_eval (rs : Stream.Readers) (p : Code) (s : State) :
    (p.meter rs s).1 = p.eval rs s := by
  unfold meter
  induction p generalizing s with
  | skip | stop | set | emit | finish => rfl
  | seq a b ha hb =>
    cases h : a.eval rs s with
    | none => simp [meterWith, Code.eval, ha, h]
    | some t => cases hs : t.stopped <;> simp [meterWith, Code.eval, ha, hb, h, hs]
  | branch t y z hy hz =>
    cases h : t.eval s.env with
    | none => simp [meterWith, Code.eval, h]
    | some w =>
      simp [meterWith, Code.eval, h]
      split <;> simp [hy, hz]
  | probe reader i e y z hy hz =>
    cases h : e.eval s.env with
    | none => simp [meterWith, Code.eval, h]
    | some k =>
      cases hit : (Stream.readAt rs reader)[k.toNat]? <;>
        simp [meterWith, Code.eval, h, hit, hy, hz]
  | scan _ i b hb => simp [meterWith, visits_state, hb, Code.eval]

private theorem scanCost_mono (b : Cost) {m n : Nat} (le : m ≤ n) :
    (scanCost m b).Le (scanCost n b) := by
  have := Nat.mul_le_mul_right (14 + b.ops) le
  simp only [Cost.Le, scanCost]
  omega

private theorem visits_le (i : Nat) (body : State → Option State × Cost) (b : Cost)
    (hb : ∀ s, (body s).2.Le b) (ys : List Word) (s : State) (c : Cost) (m n : Nat)
    (hc : c.Le (scanCost m b)) (len : m + ys.length ≤ n) :
    (meterVisits i body ys s c).2.Le (scanCost n b) := by
  induction ys generalizing s c m with
  | nil => exact hc.trans (scanCost_mono b (by omega))
  | cons x ys ih =>
    rw [List.length_cons] at len
    let v := (body (s.write i x)).2
    have step (k : Nat) (small : k ≤ 14) :
        (appendCost c ⟨k + v.ops,v.stack,v.control + 2⟩).Le (scanCost (m + 1) b) := by
      have h : v.Le b := hb _
      simp only [Cost.Le, scanCost, appendCost, Nat.succ_mul] at hc h ⊢
      omega
    have done := (step 5 (by decide)).trans (scanCost_mono b (show m + 1 ≤ n by omega))
    simp only [meterVisits]
    split
    · exact done
    · split
      · exact done
      · exact ih _ _ (m + 1) (step 14 (by decide)) (by omega)

theorem Code.spent_le (rs : Stream.Readers) (p : Code) (s : State) {n : Nat} (le : span (sizes rs) ≤ n) :
    (p.spent rs s).Le (p.cost n) := by
  unfold spent
  unfold meter
  induction p generalizing s with
  | skip | stop => exact Cost.Le.refl _
  | set i e => exact (e.spent_le s.env).unary
  | emit e =>
    have h := e.spent_le s.env
    simp only [meterWith, cost, emitCost, Cost.Le] at h ⊢
    omega
  | finish e => exact (e.spent_le s.env).enter (Cost.Le.refl _)
  | seq a b ha hb =>
    have h := ha s
    have done : (a.meter rs s).2.Le (appendCost (a.cost n) (b.cost n)) := by
      simp only [meter, appendCost, Cost.Le] at h ⊢
      omega
    simp only [meterWith, cost]
    split
    · exact done
    · rename_i t _
      split
      · exact done
      · have k := hb t
        simp only [appendCost, Cost.Le] at h k ⊢
        omega
  | branch t y z hy hz =>
    have h := t.spent_le s.env
    simp only [meterWith, cost]
    split
    · simp only [Cost.Le, Cost.branch] at h ⊢
      omega
    · split
      · exact h.enter ((hz s).right _)
      · exact h.enter ((hy s).left _)
  | probe reader i e y z hy hz =>
    have h := e.spent_le s.env
    have test : (probeTest (e.spent s.env)).Le (probeTest e.cost) := by
      simp only [Cost.Le, probeTest] at h ⊢
      omega
    simp only [meterWith, cost]
    split
    · simp only [Cost.Le, Cost.branch, probeTest] at h ⊢
      omega
    · split
      · rename_i v _
        have hit : (probeHit (meter rs y (s.write i v)).2).Le (probeHit (y.cost n)) := by
          have step := hy (s.write i v)
          simp only [meter, Cost.Le, probeHit, appendCost] at step ⊢
          omega
        exact test.enter (hit.left _)
      · exact test.enter ((hz s).right _)
  | scan reader i b hb =>
    have len := Nat.le_trans (Stream.length_readAt rs reader _ (bounded rs)) le
    exact visits_le i (meter rs b) (b.cost n) hb (Stream.readAt rs reader) s ⟨8,2,2⟩ 0 n
      (by simp [Cost.Le, scanCost, Nat.le_max_left]) (by simpa using len)

end Lorenz.Plugin
