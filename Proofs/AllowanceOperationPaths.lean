import Lorenz.Plugin.Pipeline.Ceiling

/-!
# Instruction paths shared by the record allowance providers

Both implementations scan pairs, look up one word per triple and
use the same consumer. The gate, the producer's entry and exit, and
the grouping work inside each visit depend on the chosen image.
-/
namespace Lorenz.Library.BatchOperations.OperationPaths
open Plugin Scalar

def polynomial (linear fixed n : Nat) := 51*(n/2)*(n/2) + linear*(n/2) + fixed

theorem mono (linear fixed : Nat) {m n : Nat} (h : m ≤ n) :
    polynomial linear fixed m ≤ polynomial linear fixed n := by
  have rows : m/2 ≤ n/2 := Nat.div_le_div_right h
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 51 rows) rows
  have := Nat.mul_le_mul_left linear rows
  unfold polynomial
  omega

/- Only the paths around dynamic countdowns need to be kept symbolic.
The two components are the peak and the fallthrough, respectively. -/
abbrev Paths := Nat × Nat

def flat (x : Nat) : Paths := (x,x)

def seq (x y : Paths) : Paths :=
  (max x.1 (x.2 + y.1), x.2 + y.2)

def test (k : Nat) (x y : Paths) : Paths :=
  (k + max x.1 y.1, k + max x.2 y.2)

def peak (x : Paths) := max x.1 x.2

def scan (r : Nat) (x : Paths) : Paths :=
  let loop := flat (12 + match r with
    | 0 => 0
    | k+1 => 5 + max x.1 (x.2 + 4) + k * (5 + x.2 + 4))
  seq (flat 2) (seq (flat 4) loop)

private def visit (group : Paths) : Paths :=
  let amount := test 7 (seq (flat 5) (seq (flat 4) group)) (flat 0)
  let payment := test 5 (seq (flat 5) amount) (flat 0)
  seq payment (flat 4)

private def producer (init finish : Nat) (group : Nat → Paths) (r : Nat) : Paths :=
  test 4 (flat 2) (seq (seq (flat init) (scan r (visit (group r)))) (flat finish))

private def consumer (r : Nat) : Paths :=
  test 4 (flat 2) (seq (seq (flat 2) (scan r (flat 71))) (flat 2))

/-- The input length, quotient and saved countdown each carry a word bound. -/
private def trips (n d : Nat) : Nat :=
  let input := Ranges.inputs 1 (fun _ => n)
  let quotient := Countdown.upper input (.bin .div (.get 0) (.const (BitVec.ofNat 32 d)))
  min 256 (Wasm.Range.upper quotient).hi

/-- Each helper is clamped to its deployment ceiling at 256 records.
Each possible record adds a lookup traversal including the call. -/
def metered (e : Entry) (gate init finish : Nat) (group : Nat → Paths)
    (n : Nat) (args : List Word) : Nat :=
  let k := Pipeline.requestWidth e [n] args
  let cost := fun r => peak (producer init finish group r)
  let bound := gate + ((7 + min (cost 256) (cost (trips n 2)) + 5) +
    (6 + min (peak (consumer 256)) (peak (consumer (trips k 3))) + 12))
  18 + 31 * min 256 (e.handoffWidth [n] args / 3) + bound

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

theorem seq_flat (x y : Nat) : seq (flat x) (flat y) = flat (x+y) := by
  simp [seq,flat]

theorem test_flat (k x y : Nat) :
    test k (flat x) (flat y) = flat (k + max x y) := rfl

private theorem peak_flat (x : Nat) : peak (flat x) = x := Nat.max_self _

theorem scan_flat (r x : Nat) : scan r (flat x) = flat (18 + r*(9+x)) := by
  simp only [scan,seq_flat]
  congr 1
  cases r <;> simp [flat,Nat.succ_mul,show 5 + x + 4 = 9 + x by omega] <;> omega

private theorem producer_peak (init finish base : Nat) (group : Nat → Paths)
    (step : ∀ r, group r = flat (base + 51*r)) (r : Nat) :
    peak (producer init finish group r) = 51*r*r + (base+39)*r + (init+finish+22) := by
  have row : visit (group r) = flat (base + 30 + 51*r) := by
    simp only [visit,step,seq_flat,test_flat]
    congr 1
    omega
  simp only [producer,row,scan_flat,seq_flat,test_flat,peak_flat]
  rw [Nat.mul_comm r (9 + _)]
  simp only [Nat.add_mul]
  omega

private theorem consumer_peak (r : Nat) : peak (consumer r) = 80*r + 26 := by
  simp only [consumer,scan_flat,seq_flat,test_flat,peak_flat]
  omega

/-- The per-record coefficient outside the grouping logic includes
39 operations for the probes and loop, 80 for the consumer and 31
for the lookup. The width used by all three is independent of control. -/
theorem metered_eq {e : Entry} {gate init finish base : Nat} {group : Nat → Paths}
    (step : ∀ r, group r = flat (base + 51*r))
    (n : Nat) (h : n ≤ 512) (args : List Word)
    (unrestricted : e.wordIndex = none) (cells : (e.quote [n]).cells = n + 3*(n/2))
    (emits : e.provider.body.priceAt false
      (Stream.Scan.allowance fun i => [n][i]?.getD 0) = 3*(n/2)) :
    metered e gate init finish group n args =
      polynomial (base+150) (gate+init+finish+96) n := by
  have width : e.handoffWidth [n] args = 3*(n/2) := by
    simp [Entry.quote] at cells
    simp [Entry.handoffWidth,unrestricted,cells]
  have handoff : Pipeline.requestWidth e [n] args = 3*(n/2) := by
    simp [Pipeline.requestWidth,width,emits]
  simp only [metered,width,handoff,producer_peak init finish base group step,consumer_peak,
    trips_eq n 2 (.inl rfl) h,trips_eq (3*(n/2)) 3 (.inr rfl) (by omega),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have limit : n/2 ≤ 256 := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 51 limit) limit
  have := Nat.mul_le_mul_left base limit
  simp only [polynomial,Nat.add_mul]
  omega

end Lorenz.Library.BatchOperations.OperationPaths
