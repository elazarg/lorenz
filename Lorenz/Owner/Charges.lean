import Lorenz.Owner.Quantity

/-!
# Symbolic gate charges and balance tests

A gate carries the peak requirement and immediate refund of an entire
path. A sequence of remaining-balance tests must also account for floors
at zero when an earlier gate was unaffordable.
-/
namespace Lorenz.Owner
open Scalar

structure Gate where
  need : Quantity
  give : Quantity
  deriving Repr

namespace Gate

def eval (g : Gate) (env : Env) : Demand :=
  .ofGate (g.need.eval env) (g.give.eval env)

def zero : Gate := ⟨.lit 0, .lit 0⟩

def seq (a b : Gate) : Gate :=
  ⟨a.need.add (b.need.sub a.give), b.give.add (a.give.sub b.need)⟩

@[simp] theorem eval_mk (need give : Quantity) (env : Env) :
    (Gate.mk need give).eval env = .ofGate (need.eval env) (give.eval env) := rfl

@[simp] theorem eval_zero (env : Env) : zero.eval env = .zero := rfl

@[simp] theorem eval_seq (a b : Gate) (env : Env) :
    (a.seq b).eval env = (a.eval env).seq (b.eval env) := by
  simp only [seq, eval, Quantity.eval_add, Quantity.eval_sub, Demand.ofGate_seq]

end Gate

structure Charges where
  steps : Gate
  cells : Gate
  frames : Gate
  deriving Repr

namespace Charges

def eval (u : Charges) (env : Env) : Usage :=
  ⟨u.steps.eval env, u.cells.eval env, u.frames.eval env⟩

def zero : Charges := ⟨.zero, .zero, .zero⟩

def tick (n : Quantity) : Charges := ⟨⟨n, .lit 0⟩, .zero, .zero⟩

def seq (u v : Charges) : Charges :=
  ⟨u.steps.seq v.steps, u.cells.seq v.cells, u.frames.seq v.frames⟩

def invoke (u : Charges) : Charges :=
  ⟨Gate.seq ⟨.lit 1,.lit 0⟩ u.steps, u.cells,
   ⟨Quantity.add (.lit 1) u.frames.need, Quantity.add (.lit 1) u.frames.give⟩⟩

@[simp] theorem eval_mk (steps cells frames : Gate) (env : Env) :
    (Charges.mk steps cells frames).eval env = ⟨steps.eval env, cells.eval env, frames.eval env⟩ := rfl

@[simp] theorem eval_zero (env : Env) : zero.eval env = .zero := rfl

@[simp] theorem eval_tick (n : Quantity) (env : Env) :
    (tick n).eval env = .tick (n.eval env) := rfl

@[simp] theorem eval_seq (a b : Charges) (env : Env) :
    (a.seq b).eval env = (a.eval env).seq (b.eval env) := by
  simp only [seq, eval, Gate.eval_seq, Usage.seq]

@[simp] theorem eval_invoke (u : Charges) (env : Env) :
    u.invoke.eval env = (u.eval env).invoke := by
  simp only [invoke, eval, Gate.eval_seq, Gate.eval_mk, Quantity.eval_add, Quantity.eval_lit,
    Usage.invoke]
  simp only [Gate.eval, Demand.ofGate, Usage.mk.injEq, Demand.mk.injEq, true_and]
  omega

end Charges

/-- The floor is the balance reached from a zero initial grant.
Together with the net change, it describes every starting grant. -/
structure Space where
  grant : Quantity
  floor : Quantity
  gate : Gate
  deriving Repr

namespace Space

def start (grant : Quantity) : Space := ⟨grant, .lit 0, .zero⟩

def after (s : Space) (g : Gate) : Space :=
  ⟨s.grant, (s.floor.add g.give).sub g.need, s.gate.seq g⟩

def eval (s : Space) (env : Env) : Nat :=
  max (s.floor.eval env) ((s.gate.eval env).remaining (s.grant.eval env))

/-- Move the requirement back to the original grant, without ever
adding a refund to the grant word. -/
def threshold (s : Space) (n : Quantity) : Quantity :=
  match s.floor, s.gate.need with
  | .lit 0, .lit 0 => n.sub s.gate.give
  | _, _ => n.whenAbove s.floor ((n.add s.gate.need).sub s.gate.give)

@[simp] theorem grant_start (grant : Quantity) : (start grant).grant = grant := rfl

@[simp] theorem grant_after (s : Space) (g : Gate) : (s.after g).grant = s.grant := rfl

@[simp] theorem eval_start (grant : Quantity) (env : Env) :
    (start grant).eval env = grant.eval env := by
  simp [start, eval, Demand.remaining, Demand.zero]

@[simp] theorem eval_after (s : Space) (g : Gate) (env : Env) :
    (s.after g).eval env = (g.eval env).remaining (s.eval env) := by
  simp only [after, eval, Gate.eval_seq, Quantity.eval_add, Quantity.eval_sub]
  simp only [Demand.remaining, Demand.seq, Gate.eval, Demand.ofGate]
  omega

theorem threshold_le (s : Space) (n : Quantity) (env : Env) :
    (s.threshold n).eval env ≤ s.grant.eval env ↔ n.eval env ≤ s.eval env := by
  unfold threshold
  split
  · simp only [eval, Gate.eval, Demand.remaining, Demand.ofGate, Quantity.eval_sub,
      Quantity.eval_lit, *]
    omega
  · simp only [eval, Gate.eval, Demand.remaining, Demand.ofGate, Quantity.eval_whenAbove,
      Quantity.eval_sub, Quantity.eval_add]
    split <;> omega

end Space
end Lorenz.Owner
