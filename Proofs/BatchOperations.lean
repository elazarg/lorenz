import Proofs.VarintBytes
import Proofs.AllowanceFastBytes
import Proofs.BatchAppendBytes

/-!
# Guest operation ceilings for a batch

The checked plans specialize at three different lengths. The decoder reads
bytes, the policy reads decoded words and the audit append reads the report.
All three quotes are monotone, so a caller can substitute an upper bound for
each length before inspecting any input. Actual work can be smaller, e.g.
when a gate refuses the call or a decoder stops at a malformed word.
-/
namespace Lorenz.Library.BatchOperations
open Plugin Scalar

def decode (n : Nat) := 58*n + 49
def policy (n : Nat) := 34*n*n + 123*n + 148 + 31*min 256 (2*n / 3)
def fastPolicy (n : Nat) := 30*n*n + 123*n + 148 + 31*min 256 (2*n / 3)
def audit (n : Nat) := 23*n + 362

theorem decode_mono {m n : Nat} (h : m ≤ n) : decode m ≤ decode n := by
  unfold decode
  omega

theorem audit_mono {m n : Nat} (h : m ≤ n) : audit m ≤ audit n := by
  unfold audit
  omega

theorem policy_mono {m n : Nat} (h : m ≤ n) : policy m ≤ policy n := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 34 h) h
  unfold policy
  omega

theorem fastPolicy_mono {m n : Nat} (h : m ≤ n) : fastPolicy m ≤ fastPolicy n := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 30 h) h
  unfold fastPolicy
  omega

/-- Savings in the certified ceiling at the same input length. -/
theorem policy_saving (n : Nat) : policy n = fastPolicy n + 4*n*n := by
  unfold policy fastPolicy
  rw [show 34 = 30+4 by rfl,Nat.add_mul,Nat.add_mul]
  omega

/- The checker keeps separate maxima for all exits and for the paths
that continue. These small arithmetic functions let the kernel expose
that calculation once at symbolic lengths, independent of local names. -/
private abbrev Paths := Nat × Nat

private def flat (x : Nat) : Paths := (x,x)

private def seq (x y : Paths) : Paths :=
  (max x.1 (x.2 + y.1), x.2 + y.2)

private def test (k : Nat) (x y : Paths) : Paths :=
  (k + max x.1 y.1, k + max x.2 y.2)

private def scan (n : Nat) (x : Paths) : Paths :=
  flat (8 + match n with
    | 0 => 0
    | k+1 => 5 + max x.1 (x.2 + 9) + k * (5 + x.2 + 9))

private def peak (x : Paths) : Nat := max x.1 x.2

private theorem seq_flat (x y : Nat) : seq (flat x) (flat y) = flat (x + y) := by
  simp [seq,flat]

private theorem test_flat (k x y : Nat) :
    test k (flat x) (flat y) = flat (k + max x y) := rfl

private theorem scan_flat (n x : Nat) : scan n (flat x) = flat (8 + n * (14 + x)) := by
  cases n <;> simp [scan,flat,Nat.succ_mul,show 5 + x + 9 = 14 + x by omega] <;> omega

private theorem peak_flat (x : Nat) : peak (flat x) = x := Nat.max_self _

private theorem decoder : ∀ n, (Varint.decoder.plan.boundAt [n]).ops =
    33 + min 760048 (peak (seq (seq (flat 4) (scan n (flat 44))) (flat 4))) := by kernel_rfl

private theorem appender : ∀ n, (BatchAppend.plan.boundAt [n]).ops =
    35 + min 94535 (peak (seq
      (seq (flat 2) (seq (flat 6) (seq (flat 2) (scan n (flat 9))))) (flat 309))) := by
  kernel_rfl

theorem decode_eq (n : Nat) (h : n ≤ 13104) :
    (Varint.decoder.plan.boundAt [n]).ops = decode n := by
  rw [decoder]
  simp only [scan_flat,seq_flat,peak_flat,decode]
  omega

theorem audit_eq (n : Nat) (h : n ≤ 4096) :
    (BatchAppend.plan.boundAt [n]).ops = audit n := by
  rw [appender]
  simp only [scan_flat,seq_flat,peak_flat,audit]
  omega

private def visit (step n : Nat) : Paths :=
  let group := seq (seq (flat 8) (scan n (flat step))) (flat 11)
  seq (seq (flat 0) (test 4 (flat 31) group)) (flat 4)

private def producer (step n : Nat) : Paths :=
  seq (seq (flat 13) (scan n (visit step n))) (flat 5)

private def consumer (n : Nat) : Paths :=
  seq (seq (flat 6) (scan n (flat 23))) (flat 5)

/-- The checks take 55 operations. The wrapper calls both helpers and
their body ceilings use the input and handoff lengths respectively.
Both producers have the same width. Only the inner scan's price changes. -/
private def metered (step n : Nat) (args : List Word) : Nat :=
  let limit := (14 + step)*512*512 + 49*512 + 26
  let k := Pipeline.requestWidth Allowance.pricedFirst [n] args
  let bound := 55 + ((7 + min limit (peak (producer step n)) + 5) +
    (6 + min 37907 (peak (consumer k)) + 12))
  18 + 31 * min 256 (Allowance.pricedFirst.handoffWidth [n] args / 3) + bound

private theorem ceilings : ∀ (n : Nat) (args : List Word),
    ((Allowance.spec.forRequest Allowance.pipeline [n] args).meter {}
      (Allowance.certificate.boundAt [n] args)).ops = metered 20 n args ∧
    ((Allowance.spec.forRequest Allowance.Fast.pipeline [n] args).meter {}
      (Allowance.Fast.certificate.boundAt [n] args)).ops = metered 16 n args := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

/-- Whenever the outer scan can run, the branch that scans the batch
again determines the larger per-visit cost. -/
private theorem producer_peak (step n : Nat) :
    peak (producer step n) = (14 + step)*n*n + 49*n + 26 := by
  by_cases nz : n = 0
  · subst n
    rfl
  have visit_cost : visit step n = flat (35 + (14 + step)*n) := by
    simp only [visit,scan_flat,seq_flat,test_flat]
    congr 1
    rw [Nat.mul_comm n (14 + step)]
    have := Nat.mul_le_mul_right n (Nat.le_add_right 14 step)
    omega
  simp only [producer,visit_cost,scan_flat,seq_flat,peak_flat]
  rw [Nat.mul_comm n (14 + _),Nat.add_mul,Nat.add_mul]
  omega

private theorem width (n : Nat) (args : List Word) :
    Allowance.pricedFirst.handoffWidth [n] args = 2*n := by
  obtain ⟨_,_,_,_,_,_,_,_,front,_⟩ := Allowance.signature
  have p := (Allowance.prices n).1
  simp [Entry.quote] at p
  simp [Entry.handoffWidth,front]
  omega

private theorem handoff (n : Nat) (args : List Word) :
    Pipeline.requestWidth Allowance.pricedFirst [n] args = 2*n := by
  unfold Pipeline.requestWidth
  rw [width,Allowance.signature.1,Allowance.producer_eq.2.2]
  simp [Allowance.producerBody,Stream.Block.priceAt,Stream.Scan.allowance,Stream.Act.count,
    Nat.mul_comm]

private theorem metered_eq (step n : Nat) (h : n ≤ 512) (args : List Word) :
    metered step n args = (14+step)*n*n + 123*n + 148 + 31*min 256 (2*n / 3) := by
  simp only [metered,width,handoff,producer_peak,consumer,scan_flat,seq_flat,peak_flat]
  have := Nat.mul_le_mul (Nat.mul_le_mul_left (14 + step) h) h
  omega

/-- The control word does not narrow the width of this producer. The
checked ceiling is the same with or without that word in the quote. -/
theorem policy_for (n : Nat) (h : n ≤ 512) (args : List Word) :
    ((Allowance.spec.forRequest Allowance.pipeline [n] args).meter {}
      (Allowance.certificate.boundAt [n] args)).ops = policy n := by
  exact (ceilings n args).1.trans (metered_eq 20 n h args)

theorem policy_eq (n : Nat) (h : n ≤ 512) (control : Word) :
    ((Allowance.spec.forRequest Allowance.pipeline [n] [control]).meter {}
      (Allowance.certificate.boundAt [n] [control])).ops = policy n :=
  policy_for n h [control]

theorem policy_all_eq (n : Nat) (h : n ≤ 512) :
    ((Allowance.spec.forRequest Allowance.pipeline [n] []).meter {}
      (Allowance.certificate.boundAt [n] [])).ops = policy n :=
  policy_for n h []

theorem fastPolicy_for (n : Nat) (h : n ≤ 512) (args : List Word) :
    ((Allowance.spec.forRequest Allowance.Fast.pipeline [n] args).meter {}
      (Allowance.Fast.certificate.boundAt [n] args)).ops = fastPolicy n := by
  exact (ceilings n args).2.trans (metered_eq 16 n h args)

theorem fastPolicy_eq (n : Nat) (h : n ≤ 512) (control : Word) :
    ((Allowance.spec.forRequest Allowance.Fast.pipeline [n] [control]).meter {}
      (Allowance.Fast.certificate.boundAt [n] [control])).ops = fastPolicy n :=
  fastPolicy_for n h [control]

theorem fastPolicy_all_eq (n : Nat) (h : n ≤ 512) :
    ((Allowance.spec.forRequest Allowance.Fast.pipeline [n] []).meter {}
      (Allowance.Fast.certificate.boundAt [n] [])).ops = fastPolicy n :=
  fastPolicy_for n h []

end Lorenz.Library.BatchOperations
