import Lorenz.Loan.Fixed
import Lorenz.Proof
import Lorenz.Proof.Client
import Lorenz.Plugin.Source
import Lorenz.Stream.Append
import Lorenz.Stream.Until

/-!
# Counting keys in initialized bins

The first scan emits one zero for each input word. The second scan can
only update those bins. A key outside the array has no effect. The
plugin accepts all inputs that pass its length and resource gates.
-/
namespace Lorenz.Library.Histogram
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def library := include_str "../lib/histogram.lorlib"

def source : Named.Source :=
  ⟨"histogram.lor", [
    ("../../lib/histogram.lorlib",library),
    ("histogram.lor",include_str "../examples/plugins/histogram.lor")]⟩

def client := (source.program? (P := fun _ => Plugin.Entry) Plugin.parse).get (by decide +kernel)

abbrev entry : Plugin.Entry := client.parsed

private def zero : Block := .seq .skip (.step (.emit (.lit 0)))

private def bump : Block := .seq .skip (.step
  (.update (.var "x") "count" (.bin .add (.var "count") (.lit 1)) "hit"))

private def body : Block :=
  let init := Block.seq .skip (.scan (.each 0 "x") zero)
  let ready := Block.seq init (.step (.assign "hit" (.lit 0)))
  .seq (.seq ready (.scan (.each 0 "x") bump)) (.step (.assign "$result" (.lit 1)))

private theorem checked : entry.provider.body = body := by kernel_rfl

/-- The source allocates the bins with an ordinary scan, including for
an empty input. The initial words are all in the pending segment. -/
private def Fresh (_ : Env) (s : Sink) (n : Nat) : Prop :=
  s.mark = 0 ∧ s.data = List.replicate n 0

private def more (n : Nat) (_ : Word) := (n+1,false)

private theorem push_data (s : Sink) (v : Word) : (s.push v).data = v :: s.data :=
  Fold.output_push { vars := [], sink := s } v [] [] false

private theorem zero_step (rs : Readers) : ImplementsUntil rs "x" zero Fresh more := by
  rintro f n x k live ⟨mark,data⟩
  refine ⟨⟨mark,?_⟩,rfl,live⟩
  change (f.sink.push 0).data = List.replicate (n+1) 0
  rw [push_data, data, List.replicate_succ]

private theorem filled (xs : List Word) (n : Nat) : foldUntil more n xs = n + xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [foldUntil, more, Bool.false_eq_true, ite_false, ih, List.length_cons]
    omega

private def count (seen : List Nat) (i : Nat) : Word := BitVec.ofNat 32 (seen.count i)

private def Holds (n : Nat) (_ : Env) (s : Sink) (seen : List Nat) : Prop :=
  s.mark = 0 ∧ s.size = n ∧ ∀ i < n, s.data.reverse[i]? = some (count seen i)

private theorem Fresh.ready {e : Env} {s : Sink} {n : Nat} (h : Fresh e s n) :
    Holds n e s [] := by
  refine ⟨h.1,?_,fun i hi => ?_⟩
  · rw [← s.length_eq,h.2,List.length_replicate]
  · simp [h.2,hi,count]

private def record (seen : List Nat) (x : Word) := (x.toNat :: seen,false)

private theorem recorded (xs : List Word) (seen : List Nat) :
    foldUntil record seen xs = (xs.map BitVec.toNat).reverse ++ seen := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => simp [foldUntil,record,ih]

open scoped Fold.Steps in
private theorem bump_step (rs : Readers) (n : Nat) :
    ImplementsUntil rs "x" bump (Holds n) record := by
  rintro f seen x k live ⟨mark,size,data⟩
  by_cases hit : x.toNat < n
  · have yes : f.sink.pending? x.toNat = some (count seen x.toNat) :=
      (Sink.pending?_eq_some_iff ..).mpr ⟨by omega,by omega,data _ hit⟩
    simp [bump,record,Holds,yes,live,mark,size]
    intro i hi
    rw [Sink.put_data _ _ _ (by omega) (by omega), List.getElem?_set, data i hi]
    by_cases eq : x.toNat = i
    · subst i
      simp [List.length_reverse, f.sink.length_eq, size, hit, count, BitVec.ofNat_add]
    · simp [count, eq]
  · have no : f.sink.pending? x.toNat = none :=
      (Sink.pending?_eq_none_iff ..).mpr (by omega)
    simp [bump,record,Holds,no,live,mark,size]
    intro i hi
    have ne : x.toNat ≠ i := by omega
    rw [data i hi]
    simp [count,ne]

/-- The output list in delivery order. Keys are compared as unsigned
integers, so no key outside the range contributes to a bin. -/
def bins (xs : List Word) : List Word :=
  (List.range xs.length).map (count (xs.map BitVec.toNat))

@[simp] theorem bins_length (xs : List Word) : (bins xs).length = xs.length := by
  simp [bins]

private theorem materialize (xs : List Word) {s : Sink} {e : Env}
    (h : Holds xs.length e s (xs.map BitVec.toNat).reverse) :
    s.data.reverse = bins xs := by
  apply List.ext_getElem
  · rw [List.length_reverse, s.length_eq, h.2.1, bins_length]
  · intro i hx hy
    have hi : i < xs.length := by rwa [bins_length] at hy
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hx, ← List.getElem?_eq_getElem hy, h.2.2 i hi]
    simp [bins,List.getElem?_range hi,count]

private theorem computed (xs : List Word) (start : Frame)
    (empty : start.sink = .empty) (active : start.stopped = false) :
    let f := exec [xs] body start
    (f.output.reverse, f.env "$result") = (bins xs,1) := by
  let filledBins := exec [xs] (.scan (.each 0 "x") zero) start
  have init : Fresh start.env start.sink 0 := by rw [empty]; exact ⟨rfl,rfl⟩
  have fill := scannedUntil (zero_step [xs]) 0 start 0 active init
  have fresh : Fresh filledBins.env filledBins.sink xs.length := by
    have h := fill.1
    change Fresh filledBins.env filledBins.sink (foldUntil more 0 xs) at h
    rwa [filled,Nat.zero_add] at h
  let ready := filledBins.write "hit" 0
  let out := exec [xs] (.scan (.each 0 "x") bump) ready
  have done := scannedUntil (bump_step [xs] xs.length) 0 ready 0 fill.2.2
    (show Holds xs.length ready.env ready.sink [] from fresh.ready)
  have result : out.sink.data.reverse = bins xs := by
    apply materialize (e := out.env)
    have h := done.1
    change Holds _ out.env out.sink (foldUntil record [] xs) at h
    rwa [recorded,List.append_nil] at h
  simp only [body, exec_seq, exec_skip, exec_step, Act.apply, Expr.eval, Expr.run,
    Block.exits, Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]
  change (out.sink.data.reverse, (out.write "$result" 1).env "$result") = _
  rw [result, Frame.env_write, ite_eq_left rfl]

theorem run (xs : List Word) : entry.provider.run [xs] [] = (bins xs,1) := by
  unfold Func.run Func.pass
  rw [checked]
  exact computed xs _ rfl rfl

theorem valid (xs : List Word) : (entry.provider.run [xs] []).2 = 1 := by rw [run]

theorem length (xs : List Word) : (entry.provider.run [xs] []).1.length = xs.length := by
  rw [run, bins_length]

theorem peak (xs : List Word) : (entry.provider.pass [xs] []).1.sink.high = xs.length := by
  rw [Func.peak_eq _ _ _ (by rw [checked]; rfl), length]

/-- The total count of a single key cannot overflow a word on a
representable input. The formula uses ordinary natural numbers. -/
theorem bin (xs : List Word) (small : xs.length < 2^32) (i : Nat) (hi : i < xs.length) :
    ((bins xs)[i]'(by rwa [bins_length])).toNat = (xs.map BitVec.toNat).count i := by
  have bound : (xs.map BitVec.toNat).count i < 2^32 :=
    Nat.lt_of_le_of_lt List.count_le_length (by simpa)
  simp [bins,count,Nat.mod_eq_of_lt bound]

/-- A bin of the actual parsed program counts occurrences of its key. -/
theorem occurrences (xs : List Word) (small : xs.length < 2^32)
    (key : Word) (hi : key.toNat < xs.length) :
    ((entry.provider.run [xs] []).1[key.toNat]'(by rwa [length])).toNat = xs.count key := by
  have eq : (xs.map BitVec.toNat).count key.toNat = xs.count key := by
    clear small hi
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.count_cons, ih, BitVec.toNat_eq]
  simpa only [run,eq] using bin xs small key.toNat hi

private def Costs (xs : List Word) (b : Block) (n : Nat) : Prop :=
  ∀ f k, ((b.code [xs]).run sem f k).2 = .tick n

private theorem Costs.seq {xs : List Word} {a b : Block} {u v : Nat}
    (left : Costs xs a u) (right : Costs xs b v) (closed : a.exits = false) :
    Costs xs (.seq a b) (u+v) := by
  intro f k
  rw [Block.code,closed]
  change ((a.code [xs]).run sem f k).2.seq (((b.code [xs]).run sem _ _).2) = _
  rw [left f k, right _ _, Usage.tick_seq]

private theorem Costs.scan {xs : List Word} {b : Block} {u : Nat}
    (each : Costs xs b u) (closed : b.exits = false) :
    Costs xs (.scan (.each 0 "x") b) (1 + (1+u)*xs.length) := by
  let visit : Code := .seq (.prim (.step (.advance (.each 0 "x")))) (b.code [xs])
  have paid (f : Frame) (k : Nat) : (visit.run sem f k).2 = .tick (1+u) := by
    rw [← Usage.tick_seq]
    exact congrArg (Usage.tick 1).seq (each _ _)
  intro f k
  rw [Block.code,closed]
  let start := {f with cursors := (xs,[]) :: f.cursors}
  change (Usage.tick 1).seq ((Prog.iter (visit.run sem) xs.length start k).2.seq (.tick 0)) = _
  rw [Prog.iter_usage paid, Usage.times_tick, Usage.tick_seq, Nat.add_zero, Usage.tick_seq]

/-- Both scans visit every key. A miss has the same source charge as
a hit. This equation concerns the Lorenz pass alone. -/
theorem work (xs : List Word) :
    (entry.provider.pass [xs] []).2 = Usage.tick (13*xs.length+6) := by
  have start : Costs xs .skip 0 := fun _ _ => rfl
  have zeros : Costs xs zero 2 := fun _ _ => Usage.zero_seq _
  have bumps : Costs xs bump 9 := fun _ _ => Usage.zero_seq _
  have ready := (start.seq (zeros.scan rfl) rfl).seq
    (b := .step (.assign "hit" (.lit 0))) (v := 2) (fun _ _ => rfl) rfl
  have done := (ready.seq (bumps.scan rfl) rfl).seq
    (b := .step (.assign "$result" (.lit 1))) (v := 2) (fun _ _ => rfl) rfl
  rw [Func.pass, checked]
  have exactCharge : Costs xs body _ := done
  rw [exactCharge _ _]
  congr 1
  omega

theorem signature :
    entry.limit = 8192 ∧ entry.provider.readers.length = 1 ∧ entry.provider.params = [] := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

theorem price : ∀ n, entry.quote [n] = ⟨13*n+10,n+n,1⟩ := by
  simp only [Plugin.Entry.quote_singleton]
  kernel_rfl

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 8192 ∧ 13*n + 10 ≤ b.steps ∧ n+n ≤ b.cells ∧ 1 ≤ b.frames

theorem admitted (n : Nat) (b : Budget) : entry.admitted [n] b = true ↔ Funded n b := by
  have uniform : entry.caps = [] := by kernel_rfl
  rw [Plugin.Entry.admitted,signature.1,uniform,price]
  by_cases h : n ≤ 8192 <;> simp [Plugin.Within,Funded,Plugin.span,h]

/-- A refused attempt offers the same counts as an acknowledged attempt. -/
theorem sent_iff (xs ys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (entry.run [xs] [] b calls host).sent = some ys ↔
      Funded xs.length b ∧ 0 < calls ∧ ys = bins xs := by
  rw [Plugin.Entry.sent_iff,run]
  simp [Plugin.sizes,admitted]

/-- Any offered payload has exact natural counts. Admission itself
ensures the counters cannot wrap, even if the host declines the call. -/
theorem sent_counts {xs ys : List Word} {b : Budget} {calls : Nat} {host : List Word → Bool}
    (sent : (entry.run [xs] [] b calls host).sent = some ys) :
    ys.length = xs.length ∧ ∀ key : Word, key.toNat < xs.length →
      (ys[key.toNat]?).map BitVec.toNat = some (xs.count key) := by
  obtain ⟨funded,_,rfl⟩ := (sent_iff xs ys b calls host).mp sent
  refine ⟨bins_length xs,fun key hi => ?_⟩
  have small := Nat.lt_of_le_of_lt funded.1 (show 8192 < 2^32 by decide)
  have inRange : key.toNat < (bins xs).length := by rwa [bins_length]
  rw [List.getElem?_eq_getElem inRange, Option.map_some]
  simpa only [run] using congrArg some (occurrences xs small key hi)

end Lorenz.Library.Histogram
