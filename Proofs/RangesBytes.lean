import Proofs.Ranges
import Proofs.RangeReplay
import Lorenz.Plugin.Publication

/-!
# One range-counting algorithm with two memory layouts

A caller reserves a region for each reader and initializes a prefix
of each. A denied call needs no initialized data. When admitted, the
stream writes one word per complete pair, even on a validation failure.
-/
namespace Lorenz.Library.Ranges
open Plugin Scalar Lorenz.Stream

structure Limits where
  timestamps : Nat
  lower : Nat
  upper : Nat

def equal : Limits := ⟨4096,4096,4096⟩
def compact : Limits := ⟨16000,128,128⟩

abbrev Funded (c : Limits) (t l h : Nat) (b : Budget) : Prop :=
  (t ≤ c.timestamps ∧ l ≤ c.lower ∧ h ≤ c.upper) ∧
    10*t + min l h*(8*Loan.bits t + 36) + 16 ≤ b.steps ∧
    t+l+h+min l h ≤ b.cells ∧ 1 ≤ b.frames

open Rates in
def stepRates : Rates :=
  plus (plus (times (lit 10) (reader 0))
    (times (pair 1 2) (plus (times (lit 8) (bits 0)) (lit 36)))) (lit 12)

/-- The entry's reader order, prices, algorithm and physical offsets
are checked against the actual source graph and submitted bytes. -/
structure Verified (c : Limits) {src code ceiling} (r : Replay src code ceiling) : Prop where
  shape : ∀ t l h, Within [t,l,h] r.entry.limit r.entry.caps ↔
    t ≤ c.timestamps ∧ l ≤ c.lower ∧ h ≤ c.upper
  readers : r.entry.provider.readers = ["times","lows","highs"]
  params : r.entry.provider.params = []
  checked : r.entry.provider.body = body
  steps : r.entry.provider.stepRates = some stepRates
  width : r.entry.provider.widthRates = some (Rates.pair 1 2)
  left : r.plan.base 1 = c.timestamps
  right : r.plan.base 2 = c.timestamps + c.lower
  scratch : r.plan.scratch = c.timestamps + c.lower + c.upper
  bound : r.certificate.deployment = ceiling

theorem verified : Verified equal deployed := by
  constructor
  · intro t l h
    have flat : deployed.entry.limit = 4096 ∧ deployed.entry.caps = [] := by
      rw [← Prod.mk.injEq]
      kernel_rfl
    rw [flat.1,flat.2]
    simp [Within,span,equal,Nat.max_le]
  all_goals kernel_rfl

theorem Compact.verified : Verified compact Compact.deployed := by
  constructor
  · intro t l h
    have sizes : Compact.deployed.entry.limit = 16000 ∧
        Compact.deployed.entry.caps = [16000,128,128] := by
      rw [← Prod.mk.injEq]
      kernel_rfl
    rw [sizes.1,sizes.2]
    change span [t,l,h] ≤ 16000 ∧
        (decide (t ≤ 16000) && (decide (l ≤ 128) && (decide (h ≤ 128) && true))) = true ↔
      t ≤ 16000 ∧ l ≤ 128 ∧ h ≤ 128
    simp [span]
    omega
  all_goals kernel_rfl

private instance validDecidable (times lows highs : List Word) :
    Decidable (Valid times lows highs) := by
  unfold Valid Search.Sorted
  infer_instance

def decision (c : Limits) (times lows highs : List Word) (b : Budget) : Publication :=
  if Funded c times.length lows.length highs.length b then
    if Valid times lows highs then .offer (payload times lows highs) else .invalid
  else .denied

namespace Verified
variable {c : Limits} {src code ceiling} {r : Replay src code ceiling} (d : Verified c r)
include d

/-- Search depth depends on the timestamp count. Only complete pairs
contribute to the search count and output width. -/
theorem price (t l h : Nat) :
    r.entry.quote [t,l,h] =
      ⟨10*t + min l h*(8*Loan.bits t + 36) + 16, t+l+h+min l h, 1⟩ := by
  simp [Entry.quote,Func.costAt,Func.widthAt,d.steps,d.width,amount,Rates.atLengths,stepRates,
    Rates.eval_plus,Rates.eval_times,Rates.eval_lit,Rates.eval_reader,Rates.eval_pair,
    Rates.eval_bits,Nat.add_assoc]

theorem admitted (t l h : Nat) (b : Budget) :
    r.entry.admitted [t,l,h] b = true ↔ Funded c t l h b := by
  rw [Entry.admitted_iff,d.shape]
  have amounts := d.price t l h
  simp only [Entry.quote,Budget.mk.injEq] at amounts
  rw [amounts.1,amounts.2.1]

theorem cells (times lows highs : List Word) (b : Budget) (calls : Nat)
    (paid : Funded c times.length lows.length highs.length b) :
    let q := r.entry.quote [times.length,lows.length,highs.length]
    (r.entry.usage [times,lows,highs] [] b calls).cells = .ofGate q.cells q.cells := by
  have gate : r.entry.admitted (sizes [times,lows,highs]) b = true :=
    (d.admitted _ _ _ b).mpr paid
  rw [Entry.cells_eq _ _ _ _ _ gate, peak _ d.checked d.readers d.params,d.price]
  simp [sizes,Nat.add_assoc]

theorem outcome (times lows highs : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    r.entry.run [times,lows,highs] [] b calls host =
      (decision c times lows highs b).finish calls host := by
  rw [Entry.run_publication]
  simp only [Entry.publication,sizes,List.map_cons,List.map_nil,d.admitted,decision]
  by_cases h : Funded c times.length lows.length highs.length b
  · have small : span [times.length,lows.length,highs.length] < 2^32 :=
      Nat.lt_of_le_of_lt ((d.shape _ _ _).mpr h.1).1 r.certificate.limit_fits
    simp only [span,List.foldr_cons,List.foldr_nil] at small
    obtain ⟨good,bad⟩ := run _ d.checked d.readers d.params times lows highs
      (by omega) (by omega) (by omega)
    by_cases valid : Valid times lows highs
    · simp [Entry.offer,valid,good valid]
    · simp [Entry.offer,valid,bad valid]
  · simp [h]

omit d in
theorem sent_iff (times lows highs out : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    ((decision c times lows highs b).finish calls host).sent = some out ↔
      Funded c times.length lows.length highs.length b ∧ Valid times lows highs ∧
      0 < calls ∧ out = payload times lows highs := by
  rw [decision]
  by_cases h : Funded c times.length lows.length highs.length b
  · rw [ite_eq_left h,and_iff_right h]
    by_cases valid : Valid times lows highs
    · rw [ite_eq_left valid,and_iff_right valid]
      by_cases credit : 0 < calls <;> simp [Publication.finish,credit]
      exact eq_comm
    · simp [valid,Publication.finish]
  · simp [h,Publication.finish]

private theorem staged {mem : Memory.Words} {times lows highs : List Word}
    (loaded : Memory.Contains mem 0 times ∧ Memory.Contains mem c.timestamps lows ∧
      Memory.Contains mem (c.timestamps+c.lower) highs) :
    Memory.Staged r.plan mem [times,lows,highs] := by
  intro i hi
  have n : r.plan.readers = 3 := by rw [r.certificate.readers,d.readers]; rfl
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · simpa [Plan.base,r.certificate.dense,Stream.readAt] using loaded.1
  · simpa [d.left,Stream.readAt] using loaded.2.1
  · simpa [d.right,Stream.readAt] using loaded.2.2

section
variable (times lows highs : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (ht : times.length < 2^32) (hl : lows.length < 2^32) (hh : highs.length < 2^32)
    (loaded : Funded c times.length lows.length highs.length (allowance steps cells frames) →
      Memory.Contains mem 0 times ∧ Memory.Contains mem c.timestamps lows ∧ Memory.Contains mem (c.timestamps+c.lower) highs)
include ht hl hh loaded

/-- The ordinary guest and the guest restricted to exactly the initialized
inputs and the used output prefix give the same answer and instruction bill.
A host refusal still counts as a publication attempt. -/
theorem execute :
    let ns := [times.length,lows.length,highs.length]
    let charge := r.bill [times,lows,highs] [] steps cells frames calls
    let result := (decision c times lows highs (allowance steps cells frames)).finish calls.toNat host
    let expected := (some result,charge.toCost)
    let go := fun a => Memory.invokeMeter r.plan code mem (ns.map (BitVec.ofNat 32))
      steps cells frames calls [] host a
    go {} = expected ∧
      go (Memory.regions r.plan ns (min lows.length highs.length)) = expected ∧
      charge.toCost.Le (r.plan.boundAt ns) ∧ charge.Fits ceiling := by
  obtain ⟨plain,watch,bound,fits⟩ := r.metered [times,lows,highs] [] steps cells frames
    calls mem host (by simp [sizes,span]; omega) (by rw [d.readers]; rfl) (by rw [d.params]; rfl) (by
      intro ok
      exact d.staged
        (loaded ((d.admitted _ _ _ _).mp ok)))
  rw [d.outcome] at plain
  rw [d.outcome,peak _ d.checked d.readers d.params] at watch
  exact ⟨plain,watch,bound,fits⟩

/-- The only possible offer is the ordered list of inclusive interval
counts. A valid empty batch still requires one call token. -/
theorem offered (out : List Word) :
    let ns := [times.length,lows.length,highs.length]
    let allowed := Funded c times.length lows.length highs.length (allowance steps cells frames) ∧
      Valid times lows highs ∧ 0 < calls.toNat ∧ out = payload times lows highs
    let sent := fun a => (r.invoke mem (ns.map (BitVec.ofNat 32)) steps cells frames calls
        [] host a).bind Outcome.sent
    (sent {} = some out ↔ allowed) ∧
      (sent (Memory.regions r.plan ns (min lows.length highs.length)) = some out ↔ allowed) := by
  obtain ⟨plain,watch,_⟩ := d.execute times lows highs steps cells frames calls mem host ht hl hh loaded
  simp only [Replay.invoke,← Memory.invokeMeter_invoke,plain,watch,Option.bind_some,sent_iff,and_self]

end

end Verified
end Lorenz.Library.Ranges
