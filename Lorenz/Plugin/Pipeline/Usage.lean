import Lorenz.Plugin.Pipeline.Mono

/-!
# Source usage of a pipeline

Dispatches reuse one frame. The external inputs stay borrowed. Each
private output stays live through its consumer, then releases its cells.
A failed validation ends execution before the next dispatch or credit split.
-/
namespace Lorenz.Plugin.Pipeline
open Scalar

/-- Usage through the last executed validity test, before settlement. -/
structure Passes where
  work : Usage
  scratch : Scratch
  valid : Bool

def passes : Pipeline → Stream.Readers → List Word → Passes
  | .last e, rs, args =>
    let r := e.provider.pass rs args
    ⟨r.2.invoke.seq (.tick 1), .single r.1.sink.high, r.1.env "$result" != 0⟩
  | .more e t, rs, args =>
    let r := e.provider.pass (rs.take e.provider.readers.length) (args.take e.provider.params.length)
    let start := r.2.invoke.seq (.tick 1)
    if r.1.env "$result" = 0 then ⟨start, .single r.1.sink.high, false⟩
    else
      let p := t.passes (r.1.output.reverse :: rs.drop e.provider.readers.length)
        (args.drop e.provider.params.length)
      ⟨start.seq p.work, .prepend r.1.sink.high p.scratch, p.valid⟩

variable (c : Pipeline) (rs : Stream.Readers) (args : List Word) (b : Budget) (calls : Nat)
  (host : List Word → Bool)

theorem passes_valid : (c.passes rs args).valid = (c.offer rs args).isSome := by
  induction c generalizing rs args with
  | last e =>
    simp only [passes, offer, Entry.offer, Stream.Func.run]
    by_cases h : (e.provider.pass rs args).1.env "$result" = 0#32 <;> simp [h]
  | more e t ih =>
    simp only [passes, offer, Entry.offer, Stream.Func.run]
    split <;> simp_all

private def borrow (cells : Nat) (body : Usage) : Usage :=
  let take : Usage := ⟨.zero,.ofGate cells 0,.zero⟩
  let give : Usage := ⟨.zero,.ofGate 0 cells,.zero⟩
  take.seq (body.seq give)

private def finishing (valid : Bool) (calls : Nat) : Nat :=
  if valid then (if 0 < calls then 2 else 1) else 0

/-- Admission precedes any borrowing. A valid pipeline pays for one quota
split attempt, then for the host invocation if credit was available. -/
def usage : Usage :=
  if c.admitted (sizes rs) args b then
    let p := c.passes rs args
    borrow ((sizes rs).sum + p.scratch.peak) (p.work.seq (.tick (finishing p.valid calls)))
  else .zero

private def charged (steps cells : Nat) : Usage :=
  ⟨.ofGate steps 0,.ofGate cells cells,.ofGate 1 1⟩

private theorem charge_pass (f : Stream.Func) (xs : Stream.Readers) (ws : List Word) :
    (f.pass xs ws).2.invoke.seq (.tick 1) =
      charged ((f.pass xs ws).2.steps.peak + 2) 0 := by
  have ticks : (f.pass xs ws).2 = .tick (f.pass xs ws).2.steps.peak := by
    rw [Stream.Fast.pass_eq]
    rfl
  rw [ticks]
  simp only [charged,Usage.invoke,Usage.seq,Usage.tick,Usage.mk.injEq,
    Demand.seq,Demand.zero,Demand.ofGate,Demand.mk.injEq]
  omega

private theorem charge_seq (x y : Nat) :
    (charged x 0).seq (charged y 0) = charged (x+y) 0 := by
  simp only [charged,Usage.seq,Usage.mk.injEq,Demand.seq,Demand.ofGate,Demand.mk.injEq]
  omega

private theorem charge_finish (n cells fee : Nat) :
    borrow cells ((charged n 0).seq (.tick fee)) = charged (n + fee) cells := by
  simp only [borrow,charged,Usage.seq,Usage.tick,Usage.mk.injEq,Demand.seq,Demand.zero,
    Demand.ofGate,Demand.mk.injEq]
  omega

private theorem charged_le {m n x y : Nat} (work : m ≤ n) (room : x ≤ y) :
    (charged m x).Le (charged n y) := by
  simp only [charged,Usage.Le,Demand.Le,Demand.ofGate]
  omega

private theorem append_steps {x y m n d fee : Nat} (first : x ≤ m) (next : y ≤ n + 2*d) :
    x + 2 + y ≤ m + n + fee + 2 * (d+1) := by omega

private theorem priced :
    let p := c.passes rs args
    let a := c.amounts (sizes rs) args
    p.work = charged p.work.steps.peak 0 ∧
      p.work.steps.peak ≤ a.1 + 2 * c.stages ∧ p.scratch.Le a.2 := by
  induction c generalizing rs args with
  | last e =>
    obtain ⟨work,room⟩ := e.local_priced rs args
    simp only [passes,charge_pass,stages,amounts]
    exact ⟨rfl,Nat.add_le_add_right work.1.1 2,Scratch.single_mono room⟩
  | more e t ih =>
    let k := e.provider.readers.length
    let r := e.provider.pass (rs.take k) (args.take e.provider.params.length)
    let ys := r.1.output.reverse :: rs.drop k
    let rest := args.drop e.provider.params.length
    obtain ⟨work,room⟩ := e.handoff_priced (rs.take k) args
    simp only [sizes,List.map_take] at work room
    have middle : r.1.output.reverse.length ≤ e.handoffWidth ((sizes rs).take k) args := by
      rw [List.length_reverse,Stream.Frame.output,Stream.Sink.length_eq]
      exact Nat.le_trans r.1.sink.bounded room
    obtain ⟨shape,steps,high⟩ := ih ys rest
    have mono := t.amounts_mono ((sizes rs).drop k) rest middle
    simp only [sizes,ys,List.map_cons,List.map_drop] at steps high
    have cost := Nat.le_trans steps (Nat.add_le_add_right mono.1 _)
    have scratch := high.trans mono.2
    have first : r.2.steps.peak ≤ e.provider.costAt ((sizes rs).take k) := work.1.1
    simp only [passes,charge_pass,stages,amounts]
    split
    · exact ⟨rfl,Nat.add_le_add (Nat.le_trans first
          (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
          (show 2 ≤ 2 * (t.stages+1) by omega),⟨room,Nat.le_trans room (Nat.le_trans
            (Nat.le_add_right ..) (Nat.le_max_left ..))⟩⟩
    · rw [shape,charge_seq]
      exact ⟨rfl,append_steps first cost,Scratch.prepend_mono room scratch⟩

/-- The quote prices each suffix at the preceding pass's width bound.
Execution supplies just the retained prefix, no longer than that bound. -/
theorem passes_priced :
    let p := c.passes rs args
    let a := c.amounts (sizes rs) args
    p.work.Le ⟨.ofGate (a.1 + 2 * c.stages) 0, .zero, .ofGate 1 1⟩ ∧ p.scratch.Le a.2 := by
  obtain ⟨shape,steps,high⟩ := c.priced rs args
  refine ⟨?_,high⟩
  rw [shape]
  exact charged_le steps (Nat.le_refl 0)

private theorem usage_eq (gate : c.admitted (sizes rs) args b = true) :
    let p := c.passes rs args
    c.usage rs args b calls =
      charged (p.work.steps.peak + finishing p.valid calls) ((sizes rs).sum + p.scratch.peak) := by
  simp only [usage,gate,ite_true]
  rw [(c.priced rs args).1,charge_finish]
  rfl

/-- Denial is free. On admission, the quote covers every executed pass
and the supplied budget funds the result even after a host refusal. -/
theorem usage_bounded :
    let q := c.quote (sizes rs) args
    let u := c.usage rs args b calls
    u.Le ⟨.ofGate q.steps 0,.ofGate q.cells q.cells,.ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  by_cases gate : c.admitted (sizes rs) args b = true
  · obtain ⟨_,steps,high⟩ := c.priced rs args
    have fee : finishing (c.passes rs args).valid calls ≤ 2 := by
      unfold finishing
      split
      · split <;> decide
      · decide
    have bound : (c.usage rs args b calls).Le
        (charged (c.quote (sizes rs) args).steps (c.quote (sizes rs) args).cells) := by
      rw [c.usage_eq rs args b calls gate]
      apply charged_le
      · simpa only [quote,Nat.add_assoc] using Nat.add_le_add steps fee
      · exact Nat.add_le_add_left high.2 _
    refine ⟨bound,Usage.Fits.mono ?_ bound⟩
    exact ((c.admitted_iff _ args b).mp gate).2
  · simp [usage,gate,Usage.zero,Usage.Le,Usage.Fits,Demand.Le,Demand.zero,Demand.ofGate]

/-- The scratch of a failing pass still counts. Skipped passes do not. -/
theorem cells_eq (gate : c.admitted (sizes rs) args b = true) :
    let n := (sizes rs).sum + (c.passes rs args).scratch.peak
    (c.usage rs args b calls).cells = .ofGate n n := by
  rw [c.usage_eq rs args b calls gate]
  rfl

/-- At each dispatch acquire the new scratch before returning the previous
buffer. A failing pass and the final one both return everything they hold. -/
def transfers : Pipeline → Stream.Readers → List Word → Nat → Demand
  | .last e, rs, args, prev =>
    let w := (e.provider.pass rs args).1.sink.high
    .ofGate w (w+prev)
  | .more e t, rs, args, prev =>
    let left := rs.take e.provider.readers.length
    let r := e.provider.pass left (args.take e.provider.params.length)
    let w := r.1.sink.high
    if r.1.env "$result" = 0 then .ofGate w (w+prev)
    else (Demand.ofGate w prev).seq
      (t.transfers (r.1.output.reverse :: rs.drop e.provider.readers.length)
        (args.drop e.provider.params.length) w)

theorem transfers_eq (prev : Nat) :
    c.transfers rs args prev = (c.passes rs args).scratch.need prev := by
  induction c generalizing rs args prev with
  | last => exact (Scratch.need_single ..).symm
  | more e t ih =>
    simp only [passes,transfers]
    split
    · exact (Scratch.need_single ..).symm
    · rw [ih,Scratch.need_prepend]

/-- The entry balance covers the external arrays, then the series of
intermediate transfers. No intermediate remains live on return. -/
theorem cells_transfers (gate : c.admitted (sizes rs) args b = true) :
    let n := (sizes rs).sum
    (c.usage rs args b calls).cells =
      (Demand.ofGate n 0).seq ((c.transfers rs args 0).seq (.ofGate 0 n)) := by
  rw [c.cells_eq rs args b calls gate,transfers_eq,Scratch.need_zero]
  simp only [Demand.ofGate,Demand.seq,Demand.mk.injEq]
  omega

theorem frames_eq (gate : c.admitted (sizes rs) args b = true) :
    (c.usage rs args b calls).frames = .ofGate 1 1 := by
  rw [c.usage_eq rs args b calls gate]
  rfl

/-- Only steps have a net cost. The next admission sees the entire cell
and frame grants again, including after failed validation. -/
theorem usage_balance :
    let u := c.usage rs args b calls
    u.Valid ∧ u.remaining b = ⟨b.steps - u.steps.peak,b.cells,b.frames⟩ := by
  by_cases gate : c.admitted (sizes rs) args b = true
  · rw [c.usage_eq rs args b calls gate]
    simp only [charged,Usage.Valid,Usage.remaining,Demand.Valid,Demand.remaining,
      Demand.ofGate,Budget.mk.injEq]
    omega
  · simp [usage,gate,Usage.remaining,Usage.zero,Demand.remaining,Demand.zero,
      Usage.Valid,Demand.Valid]

theorem sent_iff (payload : List Word) :
    (c.run rs args b calls host).sent = some payload ↔
      c.admitted (sizes rs) args b = true ∧ c.offer rs args = some payload ∧ 0 < calls := by
  cases g : c.admitted (sizes rs) args b <;> cases o : c.offer rs args <;>
    by_cases k : 0 < calls <;> simp [run,publication,g,o,Publication.finish,k]

/-- Exactly one credit is spent per publication, including a host refusal. -/
theorem conservation :
    let r := c.run rs args b calls host
    (⟨calls⟩ : Store.Quota "Calls").split r.spent =
      .inl (⟨r.remaining calls⟩, ⟨r.spent⟩) ∧ r.remaining calls + r.spent = calls := by
  intro r
  have paid : r.spent ≤ calls := by
    unfold Outcome.spent
    cases h : r.sent with
    | none => exact Nat.zero_le _
    | some out => exact ((c.sent_iff rs args b calls host out).mp h).2.2
  exact ⟨by simp [Store.Quota.split,paid,Outcome.remaining],Nat.sub_add_cancel paid⟩

theorem denied (gate : c.admitted (sizes rs) args b = false) :
    c.run rs args b calls host = ⟨0,none⟩ ∧ c.usage rs args b calls = .zero ∧
      (c.run rs args b calls host).remaining calls = calls := by
  simp [run,publication,Publication.finish,usage,gate,Outcome.remaining,Outcome.spent]

/-- Each executed pass includes dispatch and a test. A valid final result
adds one split attempt, and every publication adds a host invocation. -/
theorem step_debit (gate : c.admitted (sizes rs) args b = true) :
    (c.usage rs args b calls).steps.net =
      (c.passes rs args).work.steps.net + (if (c.offer rs args).isSome then 1 else 0) +
      (c.run rs args b calls host).spent := by
  simp only [usage,run,publication,gate,ite_true,borrow,Usage.seq,Usage.tick,
    Demand.ofGate,Demand.zero,Demand.seq,passes_valid]
  cases c.offer rs args with
  | none => simp [finishing,Publication.finish,Outcome.spent]
  | some out =>
    by_cases credit : 0 < calls <;> simp [finishing,Publication.finish,Outcome.spent,credit] <;> omega

end Lorenz.Plugin.Pipeline
