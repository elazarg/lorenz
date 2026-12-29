import Lorenz.Plugin.Code

/-!
# WebAssembly costs for plugin statements

A statement leaves the value stack unchanged. A scan pays four instructions
for the cursor and the two labels, then four for the final exit test. Each
visit pays for a test, a load into the binding and the back edge (4 + 5 + 5).
A jump to the loop label resumes inside the loop. Delimiters are free.
Both arms of a checkpoint use one local.get and one local.set.
-/
namespace Lorenz.Plugin

open Wasm

/-- Sequence two statement blocks that both preserve stack height. -/
def appendCost (a b : Cost) : Cost :=
  ⟨a.ops + b.ops, max a.stack b.stack, max a.control b.control⟩

/-- Keep the address on the stack while evaluating the stored value.
Address arithmetic costs three instructions, the store and increment five. -/
private def emitCost (e : Cost) : Cost :=
  ⟨e.ops + 8, max 2 (1 + e.stack), e.control⟩

private def scanCost (n : Nat) (b : Cost) : Cost :=
  ⟨8 + n * (14 + b.ops), max 2 b.stack, b.control + 2⟩

/-- The same input bound applies to every scan, including nested scans. -/
def Code.cost (n : Nat) : Code → Cost
  | .skip => ⟨0,0,0⟩
  | .set _ e => e.cost.unary
  | .emit e => emitCost e.cost
  | .finish e => e.cost.enter ⟨2,1,0⟩
  | .seq a b => appendCost (a.cost n) (b.cost n)
  | .branch t y z => t.cost.branch (y.cost n) (z.cost n)
  | .scan _ b => scanCost n (b.cost n)

private abbrev Run := Option State × Cost

private def chain (combine : Cost → Cost → Cost) (a : Run) (next : State → Run) : Run :=
  match a.1 with
  | none => a
  | some s =>
    let b := next s
    (b.1, combine a.2 b.2)

private def visit (i : Nat) (body : State → Run) (a : Run) (x : Word) : Run :=
  chain (fun c b => appendCost c ⟨14 + b.ops, b.stack, b.control + 2⟩)
    a (fun s => body (s.write i x))

/-- Carry the evaluated state and cost together so sequences and scans
never have to re-evaluate a prefix to find the next environment. -/
def Code.meter (xs : List Word) : Code → State → Option State × Cost
  | .skip, s => (some s, ⟨0,0,0⟩)
  | .set i e, s => ((Code.set i e).eval xs s, (e.spent s.env).unary)
  | .emit e, s => ((Code.emit e).eval xs s, emitCost (e.spent s.env))
  | .finish e, s => ((Code.finish e).eval xs s, (e.spent s.env).enter ⟨2,1,0⟩)
  | .seq a b, s => chain appendCost (meter xs a s) (meter xs b)
  | .branch t y z, s =>
    let c := t.spent s.env
    match t.eval s.env with
    | none => (none, c)
    | some w =>
      let r := if w = 0 then meter xs z s else meter xs y s
      (r.1, c.enter r.2)
  | .scan i b, s => xs.foldl (visit i (meter xs b)) (some s, ⟨8,2,2⟩)

/-- Path cost for nontrapping evaluation from `s`. -/
def Code.spent (xs : List Word) (p : Code) (s : State) : Cost := (p.meter xs s).2

private theorem chain_state (f : Cost → Cost → Cost) (a : Run) (k : State → Run) :
    (chain f a k).1 = a.1.bind (fun s => (k s).1) := by
  cases h : a.1 <;> simp [chain, h]

private theorem visits_state (i : Nat) (body : State → Run) (ys : List Word) (a : Run) :
    (ys.foldl (visit i body) a).1 = a.1.bind (visits i (fun s => (body s).1) ys) := by
  induction ys generalizing a with
  | nil => cases h : a.1 <;> simp [visits, h]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases h : a.1 <;> simp [visit, chain_state, h, visits]

theorem Code.meter_eval (xs : List Word) (p : Code) (s : State) :
    (p.meter xs s).1 = p.eval xs s := by
  induction p generalizing s with
  | skip | set | emit | finish => rfl
  | seq a b ha hb => simp [meter, chain_state, ha, hb, Code.eval]
  | branch t y z hy hz =>
    cases h : t.eval s.env with
    | none => simp [meter, Code.eval, h]
    | some w =>
      simp [meter, Code.eval, h]
      split <;> simp [hy, hz]
  | scan i b hb => simp [meter, visits_state, hb, Code.eval]

private theorem visits_le (i : Nat) (body : State → Run) (b : Cost)
    (hb : ∀ s, (body s).2.Le b) (ys : List Word) (a : Run) (m n : Nat)
    (ha : a.2.Le (scanCost m b)) (len : m + ys.length ≤ n) :
    (ys.foldl (visit i body) a).2.Le (scanCost n b) := by
  induction ys generalizing a m with
  | nil =>
    apply ha.trans
    have le := Nat.mul_le_mul_right (14 + b.ops) (show m ≤ n by omega)
    simp only [Cost.Le, scanCost]
    omega
  | cons x ys ih =>
    rw [List.foldl_cons]
    apply ih _ (m + 1) _ (by simp at len; omega)
    unfold visit chain
    split
    · simp only [Cost.Le, scanCost, Nat.succ_mul] at ha ⊢
      omega
    · rename_i s _
      have h := hb (s.write i x)
      simp only [Cost.Le, scanCost, appendCost, Nat.succ_mul] at ha h ⊢
      omega

theorem Code.spent_le (xs : List Word) (p : Code) (s : State) {n : Nat} (le : xs.length ≤ n) :
    (p.spent xs s).Le (p.cost n) := by
  unfold spent
  induction p generalizing s with
  | skip => exact Cost.Le.refl _
  | set i e => exact (e.spent_le s.env).unary
  | emit e =>
    have h := e.spent_le s.env
    simp only [meter, cost, emitCost, Cost.Le] at h ⊢
    omega
  | finish e => exact (e.spent_le s.env).enter (Cost.Le.refl _)
  | seq a b ha hb =>
    have h := ha s
    simp only [meter, chain, cost]
    split
    · simp only [appendCost, Cost.Le] at h ⊢
      omega
    · rename_i t _
      have k := hb t
      simp only [appendCost, Cost.Le] at h k ⊢
      omega
  | branch t y z hy hz =>
    have h := t.spent_le s.env
    simp only [meter, cost]
    split
    · simp only [Cost.Le, Cost.branch] at h ⊢
      omega
    · split
      · exact h.enter ((hz s).right _)
      · exact h.enter ((hy s).left _)
  | scan i b hb =>
    exact visits_le i (meter xs b) (b.cost n) hb xs (some s, ⟨8,2,2⟩) 0 n
      (by simp [Cost.Le, scanCost, Nat.le_max_left]) (by simpa)

end Lorenz.Plugin
