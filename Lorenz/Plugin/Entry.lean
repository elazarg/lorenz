import Lorenz.Plugin.Caps
import Lorenz.Stream.Fast
import Lorenz.Stream.BySize
import Lorenz.Store

/-!
# A stream with one optional host call

The host lends immutable inputs and writable scratch. It can see scratch
even when validation fails. Only the terminal call publishes a payload.
A call spends one external `Calls` unit even when the host refuses it.
-/

namespace Lorenz.Plugin
open Scalar

/-- Work on a private handoff is bounded by the number of whole records
that fit its width and by the service's own limit. -/
structure HandoffCost where
  fixed : Nat
  rate : Nat
  limit : Nat
  stride : Nat
  positive : 0 < stride
  fits : stride ≤ 2^30
  deriving DecidableEq, Repr

def HandoffCost.eval (c : HandoffCost) (width : Nat) :=
  c.fixed + c.rate * min c.limit (width / c.stride)

theorem HandoffCost.mono (c : HandoffCost) {m n : Nat} (h : m ≤ n) :
    c.eval m ≤ c.eval n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _
    (by have : m / c.stride ≤ n / c.stride := Nat.div_le_div_right h; omega)) _

structure Entry where
  provider : Stream.Func
  limit : Nat
  positive : 0 < provider.readers.length
  returns : provider.returnsWord = true
  /-- An optional bound on peak scratch, checked against the linked
  implementation. Applies both between stages and at publication. -/
  handoff : Option {i : Nat // Stream.Width.ByWord.check provider.readers provider.params
    provider.body i = true} := none
  /-- A scalar limit reserves equal regions. A tuple sets the capacity
  of each reader in signature order. -/
  caps : List Nat := []
  /-- A private transfer is charged only when another pass follows. -/
  transfer : Option HandoffCost := none

def Entry.transferSteps (e : Entry) (width : Nat) : Nat :=
  (e.transfer.map (·.eval width)).getD 0

theorem Entry.transferSteps_le {e f : Entry} {m n : Nat}
    (same : e.transfer = f.transfer) (width : m ≤ n) :
    e.transferSteps m ≤ f.transferSteps n := by
  simp only [transferSteps,same]
  cases f.transfer with
  | none => exact Nat.le_refl _
  | some c => exact c.mono width

theorem Entry.transferSteps_mono (e : Entry) {m n : Nat} (width : m ≤ n) :
    e.transferSteps m ≤ e.transferSteps n :=
  transferSteps_le rfl width

/-- The local reservation includes any private input handed to this pass. -/
abbrev Entry.maxWidth (e : Entry) := Caps.maxWidth e.provider e.caps e.limit
abbrev Entry.maxCost (e : Entry) := Caps.maxCost e.provider e.caps e.limit

/-- The argument position is part of a client's admission contract. -/
def Entry.wordIndex (e : Entry) : Option Nat := e.handoff.map Subtype.val

/-- A length-only quote retains the unconditional ceiling. -/
def Entry.handoffWidth (e : Entry) (ns : List Nat) (args : List Word) : Nat :=
  let w := e.provider.widthAt ns
  match e.wordIndex.bind (args[·]?) with
  | none => w
  | some x => min w x.toNat

theorem Entry.handoffWidth_le (e : Entry) (ns : List Nat) (args : List Word) :
    e.handoffWidth ns args ≤ e.provider.widthAt ns := by
  unfold handoffWidth
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

structure Outcome where
  status : Nat
  sent : Option (List Word)
  deriving Repr, DecidableEq

def Outcome.spent (r : Outcome) : Nat := if r.sent.isSome then 1 else 0

def Outcome.remaining (r : Outcome) (calls : Nat) : Nat := calls - r.spent

/-- One dispatch, one test, at most one split and one invocation.
Each charge uses its published reader lengths or the uniform ceiling.
Only the initialized input prefixes count toward the borrowed cells. -/
def Entry.quote (e : Entry) (ns : List Nat) : Budget :=
  ⟨e.provider.costAt ns + 4, ns.sum + e.provider.widthAt ns, 1⟩

/-- Reduce the longest input to `n` for uniform bills, keeping any
reader-specific charges at the supplied singleton shape. -/
theorem Entry.quote_singleton (e : Entry) (n : Nat) :
    e.quote [n] =
      ⟨(e.provider.stepRates.map (Stream.Rates.atLengths [n])).getD (e.provider.cost n) + 4,
        n + (e.provider.widthRates.map (Stream.Rates.atLengths [n])).getD (e.provider.width n),
        1⟩ := by
  unfold quote Stream.Func.costAt Stream.Func.widthAt
  cases e.provider.stepRates <;> cases e.provider.widthRates <;>
    simp [Stream.amount, Stream.Func.cost, Stream.Func.width]

def Entry.admitted (e : Entry) (ns : List Nat) (b : Budget) : Bool :=
  if Within ns e.limit e.caps then
    let q := e.quote ns
    decide (q.steps ≤ b.steps ∧ q.cells ≤ b.cells ∧ q.frames ≤ b.frames)
  else false

theorem Entry.admitted_iff (e : Entry) (ns : List Nat) (b : Budget) :
    e.admitted ns b = true ↔ Within ns e.limit e.caps ∧ e.provider.costAt ns + 4 ≤ b.steps ∧
      ns.sum + e.provider.widthAt ns ≤ b.cells ∧ 1 ≤ b.frames := by
  unfold admitted
  split
  · rename_i h
    rw [decide_eq_true_eq, and_iff_right h]
    rfl
  · rename_i h
    exact iff_of_false (by decide) (fun v => h v.1)

def settle (out : List Word) (flag : Word) (calls : Nat) (host : List Word → Bool) : Outcome :=
  if flag = 0 then ⟨1, none⟩
  else
    match (⟨calls⟩ : Store.Quota "Calls").split 1 with
    | .inr _ => ⟨2, none⟩
    | .inl _ => ⟨if host out then 4 else 3, some out⟩

theorem settle_eq (out : List Word) (flag : Word) (calls : Nat) (host : List Word → Bool) :
    settle out flag calls host =
      if flag = 0 then ⟨1, none⟩
      else if 0 < calls then ⟨if host out then 4 else 3, some out⟩
      else ⟨2, none⟩ := by
  cases calls <;> simp [settle, Store.Quota.split]

namespace Entry

variable (e : Entry) (rs : Stream.Readers) (args : List Word) (b : Budget)
  (calls : Nat) (host : List Word → Bool)

/-- The ABI supplies the reader and argument counts. The length gate
precedes the only pass. -/
def run : Outcome :=
  if e.admitted (sizes rs) b then
    let r := e.provider.run rs args
    settle r.1 r.2 calls host
  else ⟨0, none⟩

theorem sent_iff (payload : List Word) :
    (e.run rs args b calls host).sent = some payload ↔
      e.admitted (sizes rs) b = true ∧ (e.provider.run rs args).2 ≠ 0 ∧
      0 < calls ∧ payload = (e.provider.run rs args).1 := by
  simp only [run, settle_eq]
  split
  · split
    · simp_all
    · split
      · simp only [Option.some.injEq]
        exact ⟨fun h => ⟨by assumption, by assumption, by assumption, h.symm⟩,
          fun h => h.2.2.2.symm⟩
      · simp_all
  · simp_all

/-- For a send the split returns exactly the stated residual and debit.
Otherwise the entire grant remains with the host. -/
theorem conservation :
    let r := e.run rs args b calls host
    (⟨calls⟩ : Store.Quota "Calls").split r.spent =
      .inl (⟨r.remaining calls⟩, ⟨r.spent⟩) ∧ r.remaining calls + r.spent = calls := by
  intro r
  have paid : r.spent ≤ calls := by
    unfold Outcome.spent
    cases h : r.sent with
    | none => exact Nat.zero_le _
    | some out => exact ((e.sent_iff rs args b calls host out).mp h).2.2.1
  exact ⟨by simp [Store.Quota.split, paid, Outcome.remaining], Nat.sub_add_cancel paid⟩

/-- The pass can fill scratch even on an invalid input. Its bound is
independent of the returned flag, the word arguments and the host. -/
theorem pass_bounded :
    let r := e.provider.pass rs args
    r.2.Le (.tick (e.provider.cost (span (sizes rs)))) ∧
      r.1.sink.high ≤ e.provider.width (span (sizes rs)) :=
  ⟨e.provider.work_bounded rs args _ (bounded rs),
    e.provider.peak_bounded rs args _ (bounded rs)⟩

theorem pass_priced :
    let r := e.provider.pass rs args
    r.2.Le (.tick (e.provider.costAt (sizes rs))) ∧
      r.1.sink.high ≤ e.provider.widthAt (sizes rs) :=
  e.provider.pass_priced rs args

/-- The scalar bound covers the peak even if a checkpoint discards
the writes or validation fails. If the argument is absent, only the
unconditional bound applies. -/
theorem local_priced :
    let r := e.provider.pass rs args
    r.2.Le (.tick (e.provider.costAt (sizes rs))) ∧
      r.1.sink.high ≤ e.handoffWidth (sizes rs) args := by
  obtain ⟨work,room⟩ := e.pass_priced rs args
  refine ⟨work,?_⟩
  unfold Entry.handoffWidth
  split
  · exact room
  · rename_i x hit
    refine Nat.le_min.mpr ⟨room,?_⟩
    obtain ⟨i,idx,get⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨key,_,rfl⟩ := Option.map_eq_some_iff.mp idx
    have arg := (List.getElem?_eq_some_iff.mp get).choose
    have peak := Stream.Width.ByWord.pass key.property rs args arg
    rw [get] at peak
    exact peak

/-- An intermediate stage consumes its own word arguments only. -/
theorem handoff_priced :
    let r := e.provider.pass rs (args.take e.provider.params.length)
    r.2.Le (.tick (e.provider.costAt (sizes rs))) ∧
      r.1.sink.high ≤ e.handoffWidth (sizes rs) args := by
  have price := e.local_priced rs (args.take e.provider.params.length)
  unfold Entry.handoffWidth at price ⊢
  cases idx : e.wordIndex with
  | none => rw [idx] at price; exact price
  | some i =>
    rw [idx] at price
    obtain ⟨key,_,rfl⟩ := Option.map_eq_some_iff.mp idx
    simp only [Option.bind_some,List.getElem?_take_of_lt
      (Stream.Width.ByWord.index key.property)] at price
    exact price

theorem handoffWidth_empty (ns : List Nat) :
    e.handoffWidth ns [] = e.provider.widthAt ns := by
  unfold handoffWidth
  cases e.wordIndex <;> rfl

/-- Borrow inputs and scratch around the framed pass and return them after
the terminal checks. The check for admission itself is host work. -/
private def charge (pass : Usage) (cells finish : Nat) : Usage :=
  let borrow : Usage := ⟨.zero, .ofGate cells 0, .zero⟩
  let release : Usage := ⟨.ofGate finish 0, .ofGate 0 cells, .zero⟩
  borrow.seq (pass.invoke.seq release)

private theorem charge_le {pass : Usage} {cells finish work room : Nat}
    (steps : pass.Le (.tick work)) (space : cells ≤ room) (tail : finish ≤ 3) :
    (charge pass cells finish).Le
      ⟨.ofGate (work + 4) 0, .ofGate room room, .ofGate 1 1⟩ := by
  unfold charge
  refine (Usage.seq_mono (.refl _)
    (Usage.seq_mono (Usage.invoke_mono steps) (.refl _))).trans ?_
  simp only [Usage.seq, Usage.Le, Usage.invoke, Usage.tick,
    Demand.Le, Demand.ofGate, Demand.zero, Demand.seq]
  omega

private def finishing (flag : Word) (calls : Nat) : Nat :=
  if flag = 0 then 1 else if 0 < calls then 3 else 2

private theorem finishing_le (flag : Word) (calls : Nat) : finishing flag calls ≤ 3 := by
  unfold finishing
  split
  · decide
  · split <;> decide

/-- Realized source usage counts the largest prefix written to scratch. A failed
validation pays only the test after dispatch and the pass. An exhausted
quota also pays for the split, and either host reply pays for the call. -/
def usage : Usage :=
  if e.admitted (sizes rs) b then
    let r := e.provider.pass rs args
    charge r.2 ((sizes rs).sum + r.1.sink.high) (finishing (r.1.env "$result") calls)
  else .zero

/-- All live input words and the largest scratch prefix are borrowed
together and returned in full, including after a failed validation. -/
theorem cells_eq (gate : e.admitted (sizes rs) b = true) :
    let n := (sizes rs).sum + (e.provider.pass rs args).1.sink.high
    (e.usage rs args b calls).cells = .ofGate n n := by
  have noCells : (e.provider.pass rs args).2.cells = .zero := by
    rw [Stream.Fast.pass_eq]
    rfl
  simp only [usage, gate, ite_true, charge, Usage.seq, Usage.invoke, noCells,
    Demand.zero_seq, Demand.ofGate_seq, Nat.sub_self, Nat.add_zero]

theorem usage_bounded :
    let q := e.quote (sizes rs)
    let u := e.usage rs args b calls
    u.Le ⟨.ofGate q.steps 0, .ofGate q.cells q.cells, .ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  dsimp only [usage]
  split
  · rename_i ok
    obtain ⟨steps, written⟩ := e.pass_priced rs args
    have bound := charge_le steps (Nat.add_le_add_left written (sizes rs).sum)
      (finishing_le ((e.provider.pass rs args).1.env "$result") calls)
    refine ⟨bound, Usage.Fits.mono ?_ bound⟩
    exact ((e.admitted_iff _ b).mp ok).2
  · simp [Usage.zero, Usage.Le, Usage.Fits, Demand.Le, Demand.zero, Demand.ofGate]

/-- `Modules.Replacement.streamFitsAt_sound` supplies these pointwise inequalities.
Changing the provider can still change the validation flag or payload. -/
theorem admitted_of_replacement (old : Entry) (limit : old.limit ≤ e.limit) (same : e.caps = old.caps)
    (bounds : ∀ ns, e.provider.costAt ns ≤ old.provider.costAt ns ∧
      e.provider.widthAt ns ≤ old.provider.widthAt ns) {ns : List Nat}
    (ok : old.admitted ns b = true) : e.admitted ns b = true := by
  obtain ⟨length, work, cells, frame⟩ := (old.admitted_iff ns b).mp ok
  obtain ⟨cost, width⟩ := bounds ns
  exact (e.admitted_iff ns b).mpr ⟨same.symm ▸ Caps.within_mono length limit,
    Nat.le_trans (Nat.add_le_add_right cost 4) work,
    Nat.le_trans (Nat.add_le_add_left width ns.sum) cells, frame⟩

theorem denied (gate : e.admitted (sizes rs) b = false) :
    e.run rs args b calls host = ⟨0, none⟩ ∧ e.usage rs args b calls = .zero ∧
      (e.run rs args b calls host).remaining calls = calls := by
  simp [run, usage, gate, Outcome.remaining, Outcome.spent]

/-- Dispatch and the flag test always cost two. A nonzero flag adds one
split attempt and every sent payload adds one invocation, including refusals. -/
theorem step_debit (gate : e.admitted (sizes rs) b = true) :
    let r := e.provider.pass rs args
    (e.usage rs args b calls).steps.net =
      r.2.steps.net + 2 + (if r.1.env "$result" = 0 then 0 else 1) +
        (e.run rs args b calls host).spent := by
  simp only [usage, run, gate, ite_true, Stream.Func.run, charge, Usage.seq, Usage.invoke,
    Demand.ofGate, Demand.zero, Demand.seq, finishing, settle_eq, Outcome.spent]
  split
  · simp
    omega
  · split <;> simp <;> omega

end Entry
end Lorenz.Plugin
