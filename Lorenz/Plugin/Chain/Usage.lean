import Lorenz.Plugin.Chain.Entry

/-!
# Source usage of a two-pass chain

The two dispatches reuse one frame. The input regions and the first
pass's scratch stay live through the second pass. A failed first pass
skips the second pass and leaves the call credit untouched.
-/
namespace Lorenz.Stream

/-- Raising only the intermediate length is safe for uniform bills
and for polynomials in individual reader lengths. -/
theorem amount_cons_mono (bill : Loan.Bound) (detail : Option Rates) (ns : List Nat)
    {m n : Nat} (h : m ≤ n) :
    amount bill detail (m :: ns) ≤ amount bill detail (n :: ns) := by
  cases detail with
  | none =>
    exact bill.mono (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left ..), Nat.le_max_right ..⟩)
  | some rates =>
    unfold amount Rates.atLengths
    apply Rates.eval_mono
    intro i
    cases i with
    | zero => exact h
    | succ => exact Nat.le_refl _

theorem Func.costAt_cons_mono (f : Func) (ns : List Nat) {m n : Nat} (h : m ≤ n) :
    f.costAt (m :: ns) ≤ f.costAt (n :: ns) :=
  amount_cons_mono f.work.bill f.stepRates ns h

theorem Func.widthAt_cons_mono (f : Func) (ns : List Nat) {m n : Nat} (h : m ≤ n) :
    f.widthAt (m :: ns) ≤ f.widthAt (n :: ns) :=
  amount_cons_mono f.output.bill f.widthRates ns h

end Lorenz.Stream

namespace Lorenz.Plugin.Chain
open Scalar

variable (c : Chain)

theorem admitted_iff (ns : List Nat) (b : Budget) :
    c.admitted ns b = true ↔ span ns ≤ c.limit ∧ (c.quote ns).steps ≤ b.steps ∧
      (c.quote ns).cells ≤ b.cells ∧ (c.quote ns).frames ≤ b.frames := by
  by_cases h : span ns ≤ c.limit <;> simp [admitted, h]

variable (rs : Stream.Readers) (args : List Word) (b : Budget) (calls : Nat)
  (host : List Word → Bool)

/-- The second pass reads the retained output. Its price is monotone in
that length, which cannot exceed the first pass's high-water mark. -/
theorem passes_priced :
    let ns := sizes rs
    let left := ns.take c.cut
    let middle := c.first.provider.widthAt left
    let right := middle :: ns.drop c.cut
    let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
    let z := c.last.provider.pass (a.1.output.reverse :: rs.drop c.cut) (args.drop c.splitAt)
    a.2.Le (.tick (c.first.provider.costAt left)) ∧ a.1.sink.high ≤ middle ∧
    z.2.Le (.tick (c.last.provider.costAt right)) ∧
      z.1.sink.high ≤ c.last.provider.widthAt right := by
  let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
  obtain ⟨work,room⟩ := c.first.pass_priced (rs.take c.cut) (args.take c.splitAt)
  simp only [sizes,List.map_take] at work room
  have middle : a.1.output.reverse.length ≤ c.first.provider.widthAt ((sizes rs).take c.cut) := by
    rw [List.length_reverse,Stream.Frame.output,Stream.Sink.length_eq]
    exact Nat.le_trans a.1.sink.bounded room
  obtain ⟨last,high⟩ := c.last.pass_priced (a.1.output.reverse :: rs.drop c.cut)
    (args.drop c.splitAt)
  simp only [sizes,List.map_cons,List.map_drop] at last high
  exact ⟨work,room,
    last.trans (Usage.tick_mono (c.last.provider.costAt_cons_mono _ middle)),
    Nat.le_trans high (c.last.provider.widthAt_cons_mono _ middle)⟩

private def borrow (cells : Nat) (body : Usage) : Usage :=
  let take : Usage := ⟨.zero,.ofGate cells 0,.zero⟩
  let give : Usage := ⟨.zero,.ofGate 0 cells,.zero⟩
  take.seq (body.seq give)

private def finishing (flag : Word) (calls : Nat) : Nat :=
  if flag = 0 then 1 else if 0 < calls then 3 else 2

/-- Each invocation pays for dispatch, execution and a validity test.
Only a valid final result attempts to split a credit and possibly publish. -/
def usage : Usage :=
  if c.admitted (sizes rs) b then
    let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
    let held := (sizes rs).sum + a.1.sink.high
    let start := a.2.invoke.seq (.tick 1)
    if a.1.env "$result" = 0 then borrow held start
    else
      let z := c.last.provider.pass (a.1.output.reverse :: rs.drop c.cut) (args.drop c.splitAt)
      let finish := z.2.invoke.seq (.tick (finishing (z.1.env "$result") calls))
      borrow (held + z.1.sink.high) (start.seq finish)
  else .zero

private def charged (steps cells : Nat) : Usage :=
  ⟨.ofGate steps 0,.ofGate cells cells,.ofGate 1 1⟩

private theorem charge_pass (f : Stream.Func) (xs : Stream.Readers) (ws : List Word) (fee : Nat) :
    (f.pass xs ws).2.invoke.seq (.tick fee) =
      charged ((f.pass xs ws).2.steps.peak + 1 + fee) 0 := by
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

private theorem borrow_charge (k n : Nat) : borrow k (charged n 0) = charged n k := by
  simp only [borrow,charged,Usage.seq,Usage.mk.injEq,Demand.seq,Demand.zero,Demand.ofGate,
    Demand.mk.injEq]
  omega

private theorem charged_le {m n x y : Nat} (work : m ≤ n) (room : x ≤ y) :
    (charged m x).Le (charged n y) := by
  simp only [charged,Usage.Le,Demand.Le,Demand.ofGate]
  omega

private theorem finish_le {m n : Nat} (work : m ≤ n) (flag : Word) (calls : Nat) :
    m + 1 + finishing flag calls ≤ n + 4 := by
  unfold finishing
  split
  · omega
  · split <;> omega

/-- Denial is free. On admission the quote covers both possible paths
and the supplied budget can fund the actual path. -/
theorem usage_bounded :
    let q := c.quote (sizes rs)
    let u := c.usage rs args b calls
    u.Le ⟨.ofGate q.steps 0,.ofGate q.cells q.cells,.ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  by_cases gate : c.admitted (sizes rs) b = true
  · obtain ⟨first,room,last,high⟩ := c.passes_priced rs args
    have firstSteps := first.1.1
    have lastSteps := last.1.1
    simp only [Usage.tick,Demand.ofGate] at firstSteps lastSteps
    have bound : (c.usage rs args b calls).Le
        (charged (c.quote (sizes rs)).steps (c.quote (sizes rs)).cells) := by
      simp only [usage,gate,ite_true,charge_pass,charge_seq,borrow_charge,quote]
      split
      · apply charged_le <;> omega
      · apply charged_le
        · exact Nat.add_le_add (by omega) (finish_le lastSteps _ _)
        · omega
    refine ⟨bound, Usage.Fits.mono ?_ bound⟩
    exact ((c.admitted_iff _ b).mp gate).2
  · simp [usage,gate,Usage.zero,Usage.Le,Usage.Fits,Demand.Le,Demand.zero,Demand.ofGate]

/-- Scratch is counted even when the pass fails. If the first validation
fails, no scratch is borrowed for the second pass. -/
theorem cells_eq (gate : c.admitted (sizes rs) b = true) :
    let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
    let held := (sizes rs).sum + a.1.sink.high
    let n := if a.1.env "$result" = 0 then held else
      held + (c.last.provider.pass (a.1.output.reverse :: rs.drop c.cut)
        (args.drop c.splitAt)).1.sink.high
    (c.usage rs args b calls).cells = .ofGate n n := by
  simp only [usage,gate,ite_true,charge_pass,charge_seq,borrow_charge]
  split <;> rfl

theorem frames_eq (gate : c.admitted (sizes rs) b = true) :
    (c.usage rs args b calls).frames = .ofGate 1 1 := by
  simp only [usage,gate,ite_true,charge_pass,charge_seq,borrow_charge]
  split <;> rfl

/-- The next admission sees the entire cell and frame grants again.
Only steps have a net cost, including on an invalid result. -/
theorem usage_balance :
    let u := c.usage rs args b calls
    u.Valid ∧ u.remaining b = ⟨b.steps - u.steps.peak,b.cells,b.frames⟩ := by
  simp only [usage,charge_pass,charge_seq,borrow_charge]
  split
  · split <;> simp only [charged,Usage.Valid,Usage.remaining,Demand.Valid,Demand.remaining,
      Demand.ofGate,Budget.mk.injEq] <;> omega
  · exact ⟨Usage.valid_zero, by simp [Usage.remaining,Usage.zero,Demand.remaining,Demand.zero]⟩

theorem sent_iff (payload : List Word) :
    let a := c.first.provider.run (rs.take c.cut) (args.take c.splitAt)
    let z := c.last.provider.run (a.1 :: rs.drop c.cut) (args.drop c.splitAt)
    (c.run rs args b calls host).sent = some payload ↔
      c.admitted (sizes rs) b = true ∧ a.2 ≠ 0 ∧ z.2 ≠ 0 ∧ 0 < calls ∧ payload = z.1 := by
  simp only [run,settle_eq]
  repeat' split
  all_goals simp_all <;> exact eq_comm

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
    | some out => exact ((c.sent_iff rs args b calls host out).mp h).2.2.2.1
  exact ⟨by simp [Store.Quota.split,paid,Outcome.remaining],Nat.sub_add_cancel paid⟩

theorem denied (gate : c.admitted (sizes rs) b = false) :
    c.run rs args b calls host = ⟨0,none⟩ ∧ c.usage rs args b calls = .zero ∧
      (c.run rs args b calls host).remaining calls = calls := by
  simp [run,usage,gate,Outcome.remaining,Outcome.spent]

/-- Each executed pass pays for dispatch and a test. A valid second pass
adds a split attempt, and a sent payload adds a host invocation. -/
theorem step_debit (gate : c.admitted (sizes rs) b = true) :
    let a := c.first.provider.pass (rs.take c.cut) (args.take c.splitAt)
    let next : Int := if a.1.env "$result" = 0 then 0 else
      let z := c.last.provider.pass (a.1.output.reverse :: rs.drop c.cut) (args.drop c.splitAt)
      z.2.steps.net + 2 + (if z.1.env "$result" = 0 then 0 else 1)
    (c.usage rs args b calls).steps.net =
      a.2.steps.net + 2 + next + (c.run rs args b calls host).spent := by
  simp only [usage,run,gate,ite_true,Stream.Func.run,borrow,Usage.seq,Usage.invoke,Usage.tick,
    Demand.ofGate,Demand.zero,Demand.seq,finishing,settle_eq,Outcome.spent]
  split
  · simp <;> omega
  · split
    · simp <;> omega
    · split <;> simp <;> omega

end Lorenz.Plugin.Chain
