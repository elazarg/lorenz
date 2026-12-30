import Proofs.Merge
import Lorenz.Plugin.Replay
import Lorenz.Stream.Append

/-!
# Merging two readers through the checked guest

The client accepts every result of the wordless merge stream. Both inputs
can be empty, and a refusing host sees the same proposed payload as an
accepting host. Sortedness matters only for the order guarantee.
-/
namespace Lorenz.Library.MergePlugin
open Plugin Scalar Lorenz.Stream

def source : Named.Source :=
  ⟨"merge.lor", [("../../lib/merge.lorlib", Merge.source),
    ("merge.lor", include_str "../examples/plugins/merge.lor")]⟩

def cap : Wasm.Bill := ⟨⟨376886,4,4⟩,16,1,337⟩

def bytes : ByteArray := ⟨⟨[
  0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00,0x01,0x11,0x02,0x60,0x02,0x7f,0x7f,0x01,
  0x7f,0x60,0x06,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x01,0x7f,0x02,0x12,0x01,0x06,0x6c,
  0x6f,0x72,0x65,0x6e,0x7a,0x07,0x70,0x75,0x62,0x6c,0x69,0x73,0x68,0x00,0x00,0x03,
  0x02,0x01,0x01,0x05,0x04,0x01,0x01,0x01,0x01,0x07,0x11,0x02,0x04,0x72,0x75,0x6e,
  0x32,0x00,0x01,0x06,0x6d,0x65,0x6d,0x6f,0x72,0x79,0x02,0x00,0x0a,0x82,0x02,0x01,
  0xff,0x01,0x01,0x0a,0x7f,0x20,0x00,0x21,0x0f,0x20,0x0f,0x20,0x05,0x49,0x04,0x7f,
  0x20,0x05,0x05,0x20,0x0f,0x0b,0x21,0x0f,0x20,0x0f,0x41,0x80,0x20,0x4b,0x04,0x40,
  0x41,0x00,0x0f,0x0b,0x20,0x01,0x41,0x0e,0x20,0x0f,0x6c,0x41,0x07,0x6a,0x49,0x04,
  0x40,0x41,0x00,0x0f,0x0b,0x20,0x02,0x20,0x00,0x20,0x05,0x6a,0x41,0x02,0x20,0x0f,
  0x6c,0x6a,0x49,0x04,0x40,0x41,0x00,0x0f,0x0b,0x20,0x03,0x45,0x04,0x40,0x41,0x00,
  0x0f,0x0b,0x41,0x00,0x21,0x0b,0x41,0x00,0x21,0x0c,0x02,0x40,0x03,0x40,0x20,0x0b,
  0x20,0x00,0x4f,0x20,0x0c,0x20,0x05,0x4f,0x71,0x0d,0x01,0x20,0x0b,0x20,0x00,0x49,
  0x04,0x7f,0x20,0x0b,0x41,0x02,0x74,0x28,0x02,0x00,0x21,0x0d,0x20,0x0c,0x20,0x05,
  0x49,0x04,0x7f,0x20,0x0c,0x41,0x02,0x74,0x28,0x02,0x80,0x80,0x01,0x21,0x0e,0x20,
  0x0d,0x20,0x0e,0x4d,0x05,0x41,0x01,0x0b,0x05,0x20,0x0c,0x41,0x02,0x74,0x28,0x02,
  0x80,0x80,0x01,0x21,0x0e,0x41,0x00,0x0b,0x04,0x40,0x20,0x0d,0x21,0x09,0x20,0x0b,
  0x41,0x01,0x6a,0x21,0x0b,0x05,0x20,0x0e,0x21,0x09,0x20,0x0c,0x41,0x01,0x6a,0x21,
  0x0c,0x0b,0x20,0x0a,0x41,0x02,0x74,0x20,0x09,0x36,0x02,0x80,0x80,0x02,0x20,0x0a,
  0x41,0x01,0x6a,0x21,0x0a,0x0c,0x00,0x0b,0x0b,0x41,0x01,0x21,0x06,0x20,0x06,0x45,
  0x04,0x40,0x41,0x01,0x0f,0x0b,0x20,0x04,0x45,0x04,0x40,0x41,0x02,0x0f,0x0b,0x41,
  0x80,0x80,0x02,0x20,0x0a,0x10,0x00,0x04,0x40,0x41,0x04,0x0f,0x0b,0x41,0x03,0x0f,
  0x0b]⟩⟩

def deployed : Replay source bytes cap :=
  replay _ _ _ (by decide +kernel) (by decide +kernel)

abbrev entry : Entry := deployed.entry

private theorem uniform : entry.caps = [] := by kernel_rfl

theorem signature :
    entry.limit = 4096 ∧ entry.provider.readers.length = 2 ∧ entry.provider.params = [] ∧
    entry.provider = Merge.stream.provider.accept (.lit 1) := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

/-- Acceptance adds a constant flag without changing the merged words. -/
theorem pass (xs ys : List Word) :
    entry.provider.run [xs,ys] [] = (List.merge xs ys Merge.before, 1) := by
  rw [signature.2.2.2, Func.run_accept _ _ _ _ (by rw [Merge.body]; rfl)]
  change (Merge.merge xs ys, 1) = _
  rw [Merge.exact_output]

theorem peak (xs ys : List Word) :
    (entry.provider.pass [xs,ys] []).1.sink.high = xs.length + ys.length := by
  rw [Func.peak_eq _ _ _ (by kernel_rfl), pass, List.length_merge]

/-- This provider publishes a uniform bound in the longest reader.
Only the initialized prefixes are counted for the two inputs. -/
theorem price (a b : Nat) : entry.quote [a,b] =
    ⟨14 * max a b + 7, a + b + 2 * max a b, 1⟩ := by
  have bounds : entry.provider.stepRates = none ∧ entry.provider.widthRates = none ∧
      entry.provider.work.bill = .add (.mul (.lit 14) .size) (.lit 3) ∧
      entry.provider.output.bill = .mul (.lit 2) .size := by
    simp only [← Prod.mk.injEq]
    kernel_rfl
  obtain ⟨s,w,c,h⟩ := bounds
  simp [Entry.quote, Func.costAt, Func.widthAt, amount, s, w, c, h, Loan.Bound.eval, Nat.add_assoc]

abbrev Funded (a b : Nat) (grant : Budget) : Prop :=
  a ≤ 4096 ∧ b ≤ 4096 ∧ 14 * max a b + 7 ≤ grant.steps ∧
    a + b + 2 * max a b ≤ grant.cells ∧ 1 ≤ grant.frames

theorem admitted (a b : Nat) (grant : Budget) :
    entry.admitted [a,b] grant = true ↔ Funded a b grant := by
  rw [Entry.admitted, signature.1, uniform, price]
  simp [Within, Funded, span, Nat.max_le, and_assoc]

/-- The actual peak counts the emitted words even without a call credit.
The live inputs and scratch are both released after the invocation. -/
theorem cells (xs ys : List Word) (grant : Budget) (calls : Nat)
    (paid : Funded xs.length ys.length grant) :
    let used := 2 * (xs.length + ys.length)
    (entry.usage [xs,ys] [] grant calls).cells = .ofGate used used := by
  have gate := (admitted _ _ _).mpr paid
  simpa [sizes, peak, Nat.two_mul] using entry.cells_eq [xs,ys] [] grant calls gate

def result (xs ys : List Word) (grant : Budget) (calls : Nat) (host : List Word → Bool) : Outcome :=
  if Funded xs.length ys.length grant then
    if 0 < calls then
      let payload := List.merge xs ys Merge.before
      ⟨if host payload then 4 else 3, some payload⟩
    else ⟨2,none⟩
  else ⟨0,none⟩

theorem outcome (xs ys : List Word) (grant : Budget) (calls : Nat) (host : List Word → Bool) :
    entry.run [xs,ys] [] grant calls host = result xs ys grant calls host := by
  simp [Entry.run, sizes, admitted, pass, settle_eq, result]

/-- A refusal consumes the same credit and sees the same payload as a
successful publication. This includes the merge of two empty readers. -/
theorem sent_iff (xs ys payload : List Word) (grant : Budget) (calls : Nat)
    (host : List Word → Bool) :
    (result xs ys grant calls host).sent = some payload ↔
      Funded xs.length ys.length grant ∧ 0 < calls ∧ payload = List.merge xs ys Merge.before := by
  rw [← outcome, Entry.sent_iff]
  simp [sizes, admitted, pass]

theorem debit (xs ys : List Word) (grant : Budget) (calls : Nat) (host : List Word → Bool) :
    let out := result xs ys grant calls host
    out.spent = (if Funded xs.length ys.length grant ∧ 0 < calls then 1 else 0) ∧
      out.remaining calls + out.spent = calls := by
  constructor
  · by_cases paid : Funded xs.length ys.length grant
    · simp only [result, ite_eq_left paid, and_iff_right paid]
      split <;> rfl
    · rw [result, ite_eq_right paid, ite_eq_right (mt And.left paid)]
      rfl
  · rw [← outcome]
    exact (entry.conservation [xs,ys] [] grant calls host).2

theorem published {xs ys payload : List Word} {grant : Budget} {calls : Nat}
    {host : List Word → Bool} (sent : (result xs ys grant calls host).sent = some payload) :
    payload.Perm (xs ++ ys) ∧
    (xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) → payload.Pairwise (· ≤ ·)) := by
  rw [((sent_iff ..).mp sent).2.2, ← Merge.exact_output]
  exact ⟨Merge.preserves xs ys, Merge.sorted⟩

section
variable (xs ys : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (left : xs.length < 2^32) (right : ys.length < 2^32)
    (loaded : Funded xs.length ys.length (allowance steps cells frames) →
      Memory.Contains mem 0 xs ∧ Memory.Contains mem 4096 ys)
include left right loaded

/-- The submitted bytes return the specified result with arbitrary grants and
host replies. Staging is required only on admission. Restricting all loads
to the input prefixes and stores to exactly the merged length preserves
the result and path cost, which fit both the request and deployment bills. -/
theorem execute :
    let ns := [xs.length,ys.length]
    let bill := deployed.bill [xs,ys] [] steps cells frames calls
    let expected := (some (result xs ys (allowance steps cells frames) calls.toNat host), bill.toCost)
    let run := fun a => Memory.invokeMeter deployed.plan bytes mem (ns.map (BitVec.ofNat 32))
      steps cells frames calls [] host a
    run {} = expected ∧
      run (Memory.regions deployed.plan ns (xs.length + ys.length)) = expected ∧
      bill.toCost.Le (deployed.plan.boundAt ns) ∧ bill.Fits cap := by
  obtain ⟨limit,count,arity,_⟩ := signature
  have flat := uniform
  unfold entry at limit count arity flat
  obtain ⟨plain,watched,bounds⟩ := deployed.metered [xs,ys] [] steps cells frames calls mem host
    (by simp [sizes,span]; omega) (by rw [count]; rfl) (by rw [arity]; rfl) (by
      intro gate
      obtain ⟨hx,hy⟩ := loaded ((admitted xs.length ys.length _).mp gate)
      exact deployed.staged_pair count limit flat hx hy)
  rw [outcome] at plain
  rw [outcome, peak] at watched
  exact ⟨plain,watched,bounds⟩

/-- The checked binary attempts publication exactly on admission with
one available credit, independently of the host's reply. -/
theorem publishes (payload : List Word) :
    (deployed.invoke mem [BitVec.ofNat 32 xs.length, BitVec.ofNat 32 ys.length]
      steps cells frames calls [] host).bind Outcome.sent = some payload ↔
      Funded xs.length ys.length (allowance steps cells frames) ∧
        0 < calls.toNat ∧ payload = List.merge xs ys Merge.before := by
  have run := (execute xs ys steps cells frames calls mem host left right loaded).1
  simp only [List.map_cons, List.map_nil] at run
  rw [Replay.invoke, ← Memory.invokeMeter_invoke, run]
  exact sent_iff ..

end

end Lorenz.Library.MergePlugin
