import Proofs.AllowanceRowsBytes

/-!
# Guest operations for fixed-width allowance records

Every two input words pay for one more record. The quote uses the same
number of complete records on odd inputs, even though the producer
rejects an incomplete batch before doing any scans.
-/
namespace Lorenz.Library.BatchOperations
open Plugin Scalar
open Allowance.Records (pricedFirst pipeline certificate)

def rowPolicy (n : Nat) := 51*(n/2)*(n/2) + 212*(n/2) + 172

theorem rowPolicy_mono {m n : Nat} (h : m ≤ n) : rowPolicy m ≤ rowPolicy n := by
  have rows : m/2 ≤ n/2 := Nat.div_le_div_right h
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 51 rows) rows
  unfold rowPolicy
  omega

private theorem width (n : Nat) (args : List Word) :
    pricedFirst.handoffWidth [n] args = 3*(n/2) := by
  obtain ⟨_,_,_,_,_,_,_,_,front,_⟩ := Allowance.Records.signature
  have p := (Allowance.Records.prices n).1
  simp [Entry.quote] at p
  simp [Entry.handoffWidth,front]
  omega

private theorem handoff (n : Nat) (args : List Word) :
    Pipeline.requestWidth pricedFirst [n] args = 3*(n/2) := by
  unfold Pipeline.requestWidth
  rw [width,Allowance.Records.signature.1,Allowance.Records.producer_eq.2.2]
  simp [Allowance.Records.producerBody,Stream.Block.priceAt,Stream.Scan.allowance,
    Stream.Act.count,Nat.mul_comm]

/- Only the paths around dynamic countdowns need to be kept symbolic.
The two components are the peak and the fallthrough, respectively. -/
private abbrev Paths := Nat × Nat

private def flat (x : Nat) : Paths := (x,x)

private def seq (x y : Paths) : Paths :=
  (max x.1 (x.2 + y.1), x.2 + y.2)

private def test (k : Nat) (x y : Paths) : Paths :=
  (k + max x.1 y.1, k + max x.2 y.2)

private def peak (x : Paths) := max x.1 x.2

private def scan (r : Nat) (x : Paths) : Paths :=
  let loop := flat (12 + match r with
    | 0 => 0
    | k+1 => 5 + max x.1 (x.2 + 4) + k * (5 + x.2 + 4))
  seq (flat 2) (seq (flat 4) loop)

private def visit (r : Nat) : Paths :=
  let group := seq (seq (flat 15) (scan r (flat 42))) (flat 29)
  let amount := test 7 (seq (flat 5) (seq (flat 4) group)) (flat 0)
  let payment := test 5 (seq (flat 5) amount) (flat 0)
  seq payment (flat 4)

private def producer (r : Nat) : Paths :=
  test 4 (flat 2) (seq (seq (flat 4) (scan r (visit r))) (flat 5))

private def consumer (r : Nat) : Paths :=
  test 4 (flat 2) (seq (seq (flat 2) (scan r (flat 71))) (flat 2))

/-- The input length, quotient and saved countdown each carry a word bound. -/
private def trips (n d : Nat) : Nat :=
  let input := Ranges.inputs 1 (fun _ => n)
  let quotient := Countdown.upper input (.bin .div (.get 0) (.const (BitVec.ofNat 32 d)))
  min 256 (Wasm.Range.upper quotient).hi

/-- The gate costs 67 operations. The two helpers are independently
clamped to their deployment ceilings. Each possible record adds one
lookup traversal step, including the call. -/
private def metered (n : Nat) (args : List Word) : Nat :=
  let k := Pipeline.requestWidth pricedFirst [n] args
  let bound := 67 + ((7 + min 3368223 (peak (producer (trips n 2))) + 5) +
    (6 + min 20506 (peak (consumer (trips k 3))) + 12))
  18 + 31 * min 256 (pricedFirst.handoffWidth [n] args / 3) + bound

private theorem ceiling : ∀ (n : Nat) (args : List Word),
    ((Allowance.spec.forRequest pipeline [n] args).meter {}
      (certificate.boundAt [n] args)).ops = metered n args := by kernel_rfl

private theorem trips_eq (n d : Nat) (size : d = 2 ∨ d = 3) (h : n ≤ d*256) :
    trips n d = n/d := by
  have capped : n ≤ 2^32-1 := by rcases size with rfl|rfl <;> omega
  have range : Wasm.Range.binary .div (.upper n) (.literal (BitVec.ofNat 32 d)) =
      some (.upper (n/d)) := by
    by_cases pos : n = 0
    · subst n
      rcases size with rfl|rfl <;> rfl
    have left : (Wasm.Range.upper n).single = none := by
      simp [Wasm.Range.single,Wasm.Range.upper,Nat.min_eq_left capped,Ne.symm pos]
    rw [Wasm.Range.binary,left]
    change (if 0 < (BitVec.ofNat 32 d).toNat then
      some (Wasm.Range.upper (min n (2^32-1) / (BitVec.ofNat 32 d).toNat)) else none) = _
    rw [Nat.min_eq_left capped]
    rcases size with rfl|rfl <;> rfl
  unfold trips
  change min 256 (Wasm.Range.upper (((Wasm.Expr.analyze (Ranges.inputs 1 (fun _ => n))
    (.bin .div (.get 0) (.const (BitVec.ofNat 32 d)))).map (·.range.hi)).getD (2^32-1))).hi = _
  simp [Wasm.Expr.analyze,Ranges.inputs,range]
  simp [Wasm.Range.upper]
  rcases size with rfl|rfl <;> omega

private theorem seq_flat (x y : Nat) : seq (flat x) (flat y) = flat (x+y) := by
  simp [seq,flat]

private theorem test_flat (k x y : Nat) :
    test k (flat x) (flat y) = flat (k + max x y) := rfl

private theorem peak_flat (x : Nat) : peak (flat x) = x := Nat.max_self _

private theorem scan_flat (r x : Nat) : scan r (flat x) = flat (18 + r*(9+x)) := by
  simp only [scan,seq_flat]
  congr 1
  cases r <;> simp [flat,Nat.succ_mul,show 5 + x + 4 = 9 + x by omega] <;> omega

private theorem producer_peak (r : Nat) :
    peak (producer r) = 51*r*r + 101*r + 31 := by
  have row : visit r = flat (92 + 51*r) := by
    simp only [visit,scan_flat,seq_flat,test_flat]
    congr 1
    omega
  simp only [producer,row,scan_flat,seq_flat,test_flat,peak_flat]
  rw [Nat.mul_comm r (9 + _),Nat.add_mul,Nat.add_mul]
  omega

private theorem consumer_peak (r : Nat) : peak (consumer r) = 80*r + 26 := by
  simp only [consumer,scan_flat,seq_flat,test_flat,peak_flat]
  omega

private theorem metered_eq (n : Nat) (h : n ≤ 512) (args : List Word) :
    metered n args = rowPolicy n := by
  simp only [metered,width,handoff,producer_peak,consumer_peak,
    trips_eq n 2 (.inl rfl) h,trips_eq (3*(n/2)) 3 (.inr rfl) (by omega),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have limit : n/2 ≤ 256 := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 51 limit) limit
  unfold rowPolicy
  omega

/-- The ceiling holds whether the caller supplies the control word
at quote time or leaves it unknown. -/
theorem rowPolicy_for (n : Nat) (h : n ≤ 512) (args : List Word) :
    ((Allowance.spec.forRequest pipeline [n] args).meter {}
      (certificate.boundAt [n] args)).ops = rowPolicy n :=
  (ceiling n args).trans (metered_eq n h args)

theorem rowPolicy_eq (n : Nat) (h : n ≤ 512) (control : Word) :
    ((Allowance.spec.forRequest pipeline [n] [control]).meter {}
      (certificate.boundAt [n] [control])).ops = rowPolicy n :=
  rowPolicy_for n h [control]

theorem rowPolicy_all_eq (n : Nat) (h : n ≤ 512) :
    ((Allowance.spec.forRequest pipeline [n] []).meter {}
      (certificate.boundAt [n] [])).ops = rowPolicy n :=
  rowPolicy_for n h []

end Lorenz.Library.BatchOperations
