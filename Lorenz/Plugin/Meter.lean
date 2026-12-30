import Lorenz.Plugin.Code
import Lorenz.Stream.Index

/-!
# WebAssembly costs for plugin statements

A statement leaves the value stack unchanged. Each traversal pays for its
cursors, labels and first exit test up front. Continuing pays for the back
edge and the next test. A break skips both. A one-reader scan pays eight
instructions up front, five per load and nine per continuation. Zipping
loads both heads. Merging charges the comparison only while both readers
have words remaining. Delimiters are free.
Both arms of a checkpoint use one local.get and one local.set.
A probe checks its index once. Only a hit loads and binds a word.
Updates also check the lower boundary of the pending segment.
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

/-- Save the index, compare it to the mark and length, and combine the
two flags. The first flag stays on the stack during the second comparison. -/
def updateTest (c : Cost) : Cost := ⟨c.ops + 7, max 3 c.stack, c.control⟩

/-- Load and bind the old word, then leave the store address below the
replacement expression. A trap skips the store and success flag. -/
def updateTrap (c : Cost) : Cost := ⟨c.ops + 8, max 2 (1 + c.stack), c.control⟩

def updateHit (c : Cost) : Cost := ⟨c.ops + 11, max 2 (1 + c.stack), c.control⟩

/-- A read-only hit binds the old word (five instructions) and
sets the hit flag (two). There is no address for a store. -/
def readHit : Cost := ⟨7,2,0⟩

def updateMiss : Cost := ⟨2,1,0⟩

/-- Keep the address on the stack while evaluating the stored value.
Address arithmetic costs three instructions, the store and increment five. -/
private def emitCost (e : Cost) : Cost :=
  ⟨e.ops + 8, max 2 (1 + e.stack), e.control⟩

/-- Two nested tests, both loads, the comparator, and a branch to
bind the chosen item and increment only its cursor. -/
def mergeFee (c : Cost) : Cost := ⟨25 + c.ops, max 2 c.stack, c.control + 4⟩

namespace Traversal

/-- Initialize the cursors, enter the block and loop, and check for exit.
Zip pays seven operations once to select and save the shorter length.
A countdown likewise clamps its initial word before testing for zero. -/
def setup : Traversal → Cost
  | .each .. | .times .. => ⟨8,2,2⟩
  | .zip .. => ⟨15,4,2⟩
  | .merge .. => ⟨14,3,2⟩
  | .down .. => ⟨12,4,2⟩

/-- Continuing pays for the branch and next guard. A merge increments
the cursor in the selected arm before the body. A countdown has already
decremented its cursor and needs only a zero test. -/
def back : Traversal → Nat
  | .down .. => 4
  | _ => 9

def maxAdvance : Traversal → Cost
  | .each .. | .down .. => ⟨5,2,2⟩
  | .zip .. => ⟨10,2,2⟩
  | .merge _ _ _ _ prefer _ => mergeFee prefer.cost
  | .times .. => ⟨0,0,2⟩

/-- No comparison runs when either reader is exhausted. -/
def advanceFee (t : Traversal) (rest : Tails) (s : State) : Cost :=
  match t with
  | .merge _ _ x y prefer _ =>
    if rest.1.isEmpty then ⟨17,2,3⟩
    else if rest.2.isEmpty then ⟨21,2,4⟩
    else mergeFee (prefer.spent (store (store s.env x (rest.1.headD 0)) y (rest.2.headD 0)))
  | _ => t.maxAdvance

theorem advanceFee_le (t : Traversal) (rest : Tails) (s : State) :
    (t.advanceFee rest s).Le t.maxAdvance := by
  cases t with
  | each | zip | times | down => exact Cost.Le.refl _
  | merge _ _ x y prefer _ =>
    have h := prefer.spent_le (store (store s.env x (rest.1.headD 0)) y (rest.2.headD 0))
    simp only [advanceFee, maxAdvance]
    split
    · simp only [Cost.Le, mergeFee]; omega
    · split <;> simp only [Cost.Le, mergeFee] at h ⊢ <;> omega

theorem visits_le (t : Traversal) (rs : Stream.Readers) (len : Nat → Nat)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) : t.visits rs ≤ t.trips len := by
  cases t with
  | each r _ => exact le r
  | zip a b _ _ =>
    have x := le a
    have y := le b
    simp only [visits, count, inputs, trips]
    omega
  | merge a b _ _ _ _ => exact Nat.add_le_add (le a) (le b)
  | times | down => exact Nat.le_refl _

/-- Each visit adds work but can reuse the same operand and label stacks.
The body runs inside the two labels, after the advance branches close. -/
def loopCost (t : Traversal) (n : Nat) (b : Cost) : Cost :=
  let step := appendCost t.maxAdvance {b with control := b.control + 2}
  appendCost t.setup {step with ops := n * (step.ops + t.back)}

end Traversal

/-- A uniform reader bound supplies the traversal count for every loop. -/
def Code.cost (n : Nat) : Code → Cost
  | .skip => ⟨0,0,0⟩
  | .stop => ⟨1,0,0⟩
  | .set _ e => e.cost.unary
  | .emit e => emitCost e.cost
  | .finish e => e.cost.enter ⟨2,1,0⟩
  | .update index _ value _ =>
    (updateTest index.cost).branch (value.elim readHit fun v => updateHit v.cost) updateMiss
  | .seq a b => appendCost (a.cost n) (b.cost n)
  | .branch t y z => t.cost.branch (y.cost n) (z.cost n)
  | .probe _ _ e y z => (probeTest e.cost).branch (probeHit (y.cost n)) (z.cost n)
  | .loop t b => t.loopCost (t.trips fun _ => n) (b.cost n)

/-- The accumulated cost includes the exit test before this visit.
Only the scan that observes a break resets the flag. -/
def meterVisits (t : Traversal) (body : State → Option State × Cost) :
    Nat → Tails → State → Cost → Option State × Cost
  | 0, _, s, c => (some s, c)
  | k+1, rest, s, c =>
    let next := appendCost c (t.advanceFee rest s)
    match t.advance rest s k with
    | none => (none, next)
    | some (tail,u) =>
      let r := body u
      let done := appendCost next {r.2 with control := r.2.control + 2}
      match r.1 with
      | none => (none, done)
      | some v =>
        if v.stopped then (some {v with stopped := false}, done)
        else meterVisits t body k tail v {done with ops := done.ops + t.back}

/-- Carry the evaluated state and cost together so sequences and scans
never have to re-evaluate a prefix to find the next environment. -/
def Code.meterWith (rs : Stream.Readers) (load : Nat → Nat → Option Word) : Code → State → Option State × Cost
  | .skip, s => (some s, ⟨0,0,0⟩)
  | .stop, s => (some {s with stopped := true}, ⟨1,0,0⟩)
  -- Charge the expression before passing the state to the executor.
  -- Keeping the old state alive here forces a copy on every push.
  | .set i e, s =>
    let c := e.spent s.env
    ((Code.set i e).eval rs s, c.unary)
  | .emit e, s =>
    let c := e.spent s.env
    ((Code.emit e).eval rs s, emitCost c)
  | .finish e, s =>
    let c := e.spent s.env
    ((Code.finish e).eval rs s, c.enter ⟨2,1,0⟩)
  | .update index old value hit, s =>
    let c := index.spent s.env
    match index.eval s.env with
    | none => (none, c)
    | some k =>
      match s.sink.pending? k.toNat with
      | none => (some (s.write hit 0), (updateTest c).enter updateMiss)
      | some w =>
        let t := s.write old w
        match value with
        | none => (some (t.write hit 1), (updateTest c).enter readHit)
        | some value =>
          let v := value.spent t.env
          match value.eval t.env with
          | none => (none, (updateTest c).enter (updateTrap v))
          | some x =>
            (some (({t with sink := s.sink.put k.toNat x} : State).write hit 1),
              (updateTest c).enter (updateHit v))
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
  | .loop t b, s => meterVisits t (meterWith rs load b) (t.fuel rs s) (t.inputs rs) s t.setup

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

private theorem visits_state (t : Traversal) (body : State → Option State × Cost) (k : Nat)
    (rest : Tails) (s : State) (c : Cost) :
    (meterVisits t body k rest s c).1 = visits t (fun u => (body u).1) k rest s := by
  induction k generalizing rest s c with
  | zero => rfl
  | succ k ih =>
    rw [meterVisits, visits]
    cases h : t.advance rest s k with
    | none => rfl
    | some p =>
      obtain ⟨tail,u⟩ := p
      simp only [bind, Option.bind]
      cases h : (body u).1 with
      | none => rfl
      | some v =>
        simp only
        split
        · rfl
        · exact ih _ _ _

theorem Code.meter_eval (rs : Stream.Readers) (p : Code) (s : State) :
    (p.meter rs s).1 = p.eval rs s := by
  unfold meter
  induction p generalizing s with
  | skip | stop | set | emit | finish => rfl
  | update index old value hit =>
    cases h : index.eval s.env with
    | none => simp [meterWith, Code.eval, h]
    | some k =>
      cases pos : s.sink.pending? k.toNat with
      | none => simp [meterWith, Code.eval, h, pos]
      | some w =>
        cases value with
        | none => simp [meterWith, Code.eval, h, pos]
        | some value =>
          cases v : value.eval (s.write old w).env <;>
            simp only [meterWith, Code.eval, h, pos, bind, Option.bind, v] <;> rfl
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
  | loop t b hb => simp [meterWith, visits_state, hb, Code.eval]

private theorem loopCost_mono (t : Traversal) (b : Cost) {m n : Nat} (le : m ≤ n) :
    (t.loopCost m b).Le (t.loopCost n b) :=
  ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _, Nat.le_refl _, Nat.le_refl _⟩

private theorem visits_le (t : Traversal) (body : State → Option State × Cost) (b : Cost)
    (hb : ∀ s, (body s).2.Le b) (k : Nat) (rest : Tails) (s : State) (c : Cost) (m n : Nat)
    (hc : c.Le (t.loopCost m b)) (len : m + k ≤ n) :
    (meterVisits t body k rest s c).2.Le (t.loopCost n b) := by
  induction k generalizing rest s c m with
  | zero => exact hc.trans (loopCost_mono t b len)
  | succ k ih =>
    let next := appendCost c (t.advanceFee rest s)
    have h := t.advanceFee_le rest s
    have step (v : Cost) (hv : v.Le b) :
        let done := appendCost next {v with control := v.control + 2}
        {done with ops := done.ops + t.back}.Le (t.loopCost (m+1) b) := by
      simp only [Cost.Le, next, Traversal.loopCost, appendCost, Nat.succ_mul] at hc h hv ⊢
      omega
    have within := loopCost_mono t b (show m + 1 ≤ n by omega)
    rw [meterVisits]
    split
    · have bound := (step b (.refl _)).trans within
      simp only [Cost.Le, next, appendCost] at bound ⊢
      omega
    · rename_i tail u _
      have full := step _ (hb u)
      have stopped : (appendCost next {(body u).2 with control := (body u).2.control + 2}).Le
          (t.loopCost n b) := by
        have bound := full.trans within
        simp only [Cost.Le, appendCost] at bound ⊢
        omega
      simp only
      split
      · exact stopped
      · split
        · exact stopped
        · exact ih _ _ _ (m+1) full (by omega)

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
  | update index old value hit =>
    have h := index.spent_le s.env
    have test : (updateTest (index.spent s.env)).Le (updateTest index.cost) := by
      simp only [Cost.Le, updateTest] at h ⊢
      omega
    simp only [meterWith, cost]
    split
    · simp only [Cost.Le, Cost.branch, updateTest] at h ⊢
      omega
    · split
      · exact test.enter ((Cost.Le.refl updateMiss).right _)
      · rename_i w _
        cases value with
        | none => exact test.enter (Cost.Le.refl readHit)
        | some value =>
          have v := value.spent_le (s.write old w).env
          simp only [Option.elim]
          split <;> simp only [Cost.Le, Cost.enter, Cost.branch, updateTrap, updateHit] at v test ⊢ <;>
            omega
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
  | loop t b hb =>
    have len := t.visits_le rs (fun _ => n) fun i =>
      Nat.le_trans (Stream.length_readAt rs i _ (bounded rs)) le
    have fuel := Nat.le_trans (t.fuel_le rs s) len
    exact visits_le t (meter rs b) (b.cost n) hb (t.fuel rs s) (t.inputs rs) s t.setup 0 _
      (by simp [Cost.Le, Traversal.loopCost, appendCost, Nat.le_max_left]) (by simpa using fuel)

end Lorenz.Plugin
