import Lorenz.Loan.Asymptotic
import Lorenz.Loan.Program

/-!
# Recognizing loans with an exact execution price

Every scheduled partition probe has a fixed Lorenz charge, including
a probe after the window has closed. A return may skip a continuation.
The structural check below excludes that possibility in each sequence
and checks the expanded bodies of inline calls. The measure is the
Lorenz receipt. It excludes host costs such as constructing the input
vector and preparing the initial register map.
-/
namespace Lorenz

/-- A loop whose visits all return the same receipt pays exactly the
repeated charge, independently of the state and free space at each visit. -/
theorem Prog.iter_usage {α : Type} {step : α → Nat → α × Usage} {u : Usage}
    (same : ∀ a k, (step a k).2 = u) (n : Nat) (a : α) (k : Nat) :
    (Prog.iter step n a k).2 = u.times n := by
  induction n generalizing a k with
  | zero => rfl
  | succ n ih => simp only [Prog.iter, Prog.thenRun, ih, same, Usage.times]

namespace Loan
open Scalar

namespace Block
variable {len : Nat}

theorem partition_usage (q : Query) (n : Nat) (s : State len) (k : Nat) :
    (((partition q).compile len n).run sem s k).2 = Usage.tick (q.cost * bits n + 2) := by
  have probes := Prog.iter_usage (step := fun x k => sem (.probe (len := len) q) x k)
    (u := .tick q.cost) (fun _ _ => rfl)
  simp only [sem] at probes
  simp only [compile, compileFor, Prog.run, Prog.thenRun, sem, probes, Usage.times_tick, Usage.tick_seq]
  rw [Nat.add_comm 1, Nat.add_assoc]

/-- A sufficient condition for the expanded charge to be exact.
When `continues` is true, the block must also leave the caller active. -/
def fixedCost : Block → Bool → Bool
  | .skip, _ | .partition _, _ => true
  | .act .stop, c | .act .next, c | .act (.move _), c | .act (.ret _), c => !c
  | .act _, _ => true
  | .seq x y, continues => x.fixedCost true && y.fixedCost continues
  | .inlineCall _ body, _ => body.fixedCost false
  | .branch .., _ | .loop .., _ => false

private theorem write_flow (s : State len) (i : Nat) (x : Word) :
    (s.write i x).flow = s.flow := by
  unfold State.write
  split <;> rfl

private theorem quote_join_zero (b : Block) (n : Nat) (sizes : Input → Nat) :
    ((b.compileFor n sizes).quote price).join .zero = (b.compileFor n sizes).quote price := by
  have exactQuote : (b.compileFor n sizes).quote price =
      Usage.tick ((b.boundFor (fun src => some (sizes src))).eval 0) :=
    b.quoteFor n 0 (fun src => some (sizes src))
  rw [exactQuote]
  simp [Usage.join, Usage.tick, Usage.zero, Demand.join, Demand.ofGate, Demand.zero]

/-- Execution attains the core quote for this particular input schedule.
The proof follows the active guard that protects every continuation. -/
theorem fixedCost_compileFor (p : Block) {continues : Bool} (ok : p.fixedCost continues = true)
    (sizes : Input → Nat) (s : State len) (active : s.flow = .active) (k : Nat) :
    let code := p.compileFor len sizes
    let r := code.run sem s k
    r.2 = code.quote price ∧ (continues = true → r.1.flow = .active) := by
  induction p generalizing continues sizes s k with
  | skip => exact ⟨rfl, fun _ => active⟩
  | act a =>
    refine ⟨rfl, ?_⟩
    rintro rfl
    cases a <;> first
      | exact active
      | contradiction
      | simpa only [compileFor, Prog.run, sem, State.act, write_flow] using active
  | partition q =>
    have usage := partition_usage q (sizes q.src) s k
    refine ⟨usage.trans (quote (.partition q) len (sizes q.src)).symm, ?_⟩
    change continues = true →
      (((partition q).compile len (sizes q.src)).run sem s k).1.flow = .active
    rw [partition_run]
    exact fun _ => active
  | seq x y hx hy =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨usage,flow⟩ := hx first sizes s active k
    have next := hy rest sizes _ (flow rfl)
      (((x.compileFor len sizes).run sem s k).2.cells.remaining k)
    simp only [compileFor, Prog.run, Prog.thenRun, sem, flow rfl, beq_self_eq_true,
      ite_true, Sum.elim_inl, Usage.zero_seq, Prog.quote, price, quote_join_zero, Usage.tick_zero]
    refine ⟨?_, next.2⟩
    erw [next.1, usage]
  | inlineCall c body ih =>
    have inner := ih (continues := false) ok (fun src => sizes (c.source src)) (s.enter c).1 rfl
      ((Usage.tick (c.args.cost + 1)).cells.remaining k)
    simp only [compileFor, Prog.run, Prog.thenRun, sem, inner.1, Prog.quote, price]
    refine ⟨rfl, ?_⟩
    intro _
    simp only [State.leave]
    split <;> exact active
  | loop | branch => contradiction

end Block

/-- Equality with a size-indexed formula requires the actual lengths
on this schedule, including every pinned input. -/
theorem Func.execute_fixed (f : Func) (ok : f.body.fixedCost false = true)
    (buf readers args) (n : Nat) (fixed : Input → Option Nat)
    (same : ∀ src, (f.initial buf readers args).size src = (fixed src).getD n) :
    (f.execute buf readers args).2 = Usage.tick ((f.body.boundFor fixed).eval n) := by
  let s := f.initial buf readers args
  have exactQuote := (f.body.fixedCost_compileFor ok s.size s rfl 0).1
  exact exactQuote.trans (by rw [show s.size = _ from funext same, f.body.quoteFor])

/-- Transfer the growth classification to executed steps when the
inputs have exactly the specified sizes. -/
theorem Func.execute_growth (f : Func) (ok : f.body.fixedCost false = true)
    (fixed : Input → Option Nat) :
    ∃ C N : Nat, 0 < C ∧ ∀ buf readers args n, N ≤ n →
      (∀ src, (f.initial buf readers args).size src = (fixed src).getD n) →
      let scale := (f.body.boundFor fixed).growth.eval n
      let steps := (f.execute buf readers args).2.steps.peak
      scale ≤ C * steps ∧ steps ≤ C * scale := by
  obtain ⟨C,N,pos,bound⟩ := (f.body.boundFor fixed).growth_spec
  refine ⟨C,N,pos,?_⟩
  intro buf readers args n large same
  rw [f.execute_fixed ok buf readers args n fixed same]
  exact bound _ large

end Loan
end Lorenz
