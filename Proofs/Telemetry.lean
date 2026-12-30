import Proofs.RangesBytes
import Lorenz.Plugin.Pipeline.Source
import Lorenz.Plugin.Pipeline.Usage

/-!
# Timestamp counts in network byte order

The first pass validates all inputs before the encoder can run. The host
receives each octet in one word, most significant octet first.
-/
namespace Lorenz.Library.Telemetry
open Plugin Scalar Lorenz.Stream Lorenz.Stream.Fold

def source := Ranges.graph "telemetry.lor" (include_str "../examples/plugins/telemetry.lor")

def client := (source.program? (P := fun _ => Pipeline) Pipeline.parse).get (by decide +kernel)

abbrev pipeline := client.parsed
abbrev counter := pipeline.first

private def last : Pipeline → Entry
  | .last e => e
  | .more _ t => last t

abbrev encoder := last pipeline

private def visit : Block :=
  .seq (.seq .skip (.step (.emit (.bin .shr (.var "count") (.lit 8)))))
    (.step (.emit (.bin .band (.var "count") (.lit 255))))

def body : Block :=
  .seq (.seq .skip (.scan (.each 0 "count") visit)) (.step (.assign "$result" (.lit 1)))

/-- Pin both passes, their individual prices and the external capacities
to the parsed import graph with a single kernel reduction. -/
structure Signature : Prop where
  shape : pipeline = .more counter (.last encoder)
  limit : pipeline.limit = 15744
  caps : pipeline.caps = [15744,128,128]
  readers : pipeline.readers = 3
  params : pipeline.params = 0
  names : counter.provider.readers = ["times","lows","highs"]
  args : counter.provider.params = []
  count : counter.provider.body = Ranges.body
  steps : counter.provider.stepRates = some Ranges.stepRates
  width : counter.provider.widthRates = some (Rates.pair 1 2)
  encode : encoder.provider.body = body
  work : encoder.provider.stepRates = none
  room : encoder.provider.widthRates = none
  cost : encoder.provider.work.bill = .add (.mul (.lit 9) .size) (.lit 3)
  space : encoder.provider.output.bill = .mul (.lit 2) .size

theorem signature : Signature := by
  constructor
  kernel_rfls

def pair (count : Word) : List Word := [count >>> (8 : Nat), count &&& 255]

def payload (times lows highs : List Word) := (Ranges.payload times lows highs).flatMap pair

/-- Reject an odd-length report or a word outside the byte range. -/
def decode : List Word → Option (List Nat)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest =>
    if hi.toNat < 256 ∧ lo.toNat < 256 then
      (decode rest).map ((256 * hi.toNat + lo.toNat) :: ·)
    else none

private theorem decode_pair (n : Nat) (small : n ≤ 15744) (rest : List Word) :
    decode (pair (BitVec.ofNat 32 n) ++ rest) = (decode rest).map (n :: ·) := by
  have fits : n < 2^32 := by omega
  have high : ((BitVec.ofNat 32 n) >>> (8 : Nat)).toNat = n / 256 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.shiftRight_eq_div_pow]
  have low : ((BitVec.ofNat 32 n) &&& 255).toNat = n % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    exact Nat.and_two_pow_sub_one_eq_mod n 8
  simp only [pair, List.cons_append, List.nil_append, decode, high, low]
  rw [ite_eq_left (by omega), Nat.div_add_mod]

/-- Even a query matching all timestamps fits in two octets. Decoding
recovers the natural inclusive counts with no reduction modulo 65536. -/
theorem lossless (times lows highs : List Word) (small : times.length ≤ 15744) :
    decode (payload times lows highs) = some (lows.zipWith (Search.intervalCount times) highs) := by
  unfold payload Ranges.payload
  induction lows generalizing highs with
  | nil => rfl
  | cons a lows ih =>
    cases highs with
    | nil => rfl
    | cons b highs =>
      have bound : Search.intervalCount times a b ≤ 15744 :=
        Nat.le_trans List.countP_le_length small
      rw [List.zipWith_cons_cons,List.flatMap_cons,decode_pair _ bound,ih]
      rfl

theorem length (xs : List Word) : (xs.flatMap pair).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + _ = _
    omega

private def push (out : List Word) (x : Word) := (pair x).reverse ++ out

private theorem emit_pair (rs : Readers) :
    Fold.Implements rs "count" visit (fun _ out => out) push := by
  intro f x k
  simp [visit,Block.code,Block.exits,guardRunning,Prog.run,Prog.thenRun,sem,Act.apply,
    Expr.eval,Expr.run,Bin.eval,Frame.env_write,env_mk,observe,Frame.output,sink_write,
    cursors_write,push,pair]

private theorem packed (xs out : List Word) :
    xs.foldl push out = (xs.flatMap pair).reverse ++ out := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => simp [ih,push]

theorem encode (xs : List Word) :
    encoder.provider.run [xs] [] = (xs.flatMap pair,1) := by
  let start := encoder.provider.start [xs] []
  let out := exec [xs] (.scan (.each 0 "count") visit) start
  have done : out.output = xs.foldl push [] := scanned (emit_pair [xs]) rfl 0 start 0
  unfold Func.run Func.pass
  rw [signature.encode]
  change ((out.write "$result" 1).output.reverse,(out.write "$result" 1).env "$result") = _
  simp [output_write,Frame.env_write,done,packed]

theorem encoded_peak (xs : List Word) :
    (encoder.provider.pass [xs] []).1.sink.high = 2 * xs.length := by
  rw [Func.peak_eq _ _ _ (by rw [signature.encode]; rfl),encode,length]

abbrev Funded (t l h : Nat) (b : Budget) : Prop :=
  (t ≤ 15744 ∧ l ≤ 128 ∧ h ≤ 128) ∧
    10*t + min l h*(8*Loan.bits t + 45) + 21 ≤ b.steps ∧
    t+l+h+3*min l h ≤ b.cells ∧ 1 ≤ b.frames

theorem price (t l h : Nat) :
    pipeline.quote [t,l,h] [] =
      ⟨10*t + min l h*(8*Loan.bits t + 45) + 21, t+l+h+3*min l h, 1⟩ := by
  rw [signature.shape]
  simp [Pipeline.quote,Pipeline.amounts,Pipeline.stages,Pipeline.Scratch.two,
    signature.names,Entry.handoffWidth_empty,Entry.transferSteps,
    show counter.transfer = none by kernel_rfl,Func.costAt,Func.widthAt,
    signature.steps,signature.width,signature.work,signature.room,
    signature.cost,signature.space,amount,Loan.Bound.eval,Rates.atLengths,Ranges.stepRates,
    Rates.eval_plus,Rates.eval_times,Rates.eval_lit,Rates.eval_reader,Rates.eval_pair,
    Rates.eval_bits,Nat.mul_add]
  constructor <;> omega

theorem admitted (t l h : Nat) (b : Budget) :
    pipeline.admitted [t,l,h] [] b = true ↔ Funded t l h b := by
  rw [Pipeline.admitted_iff,signature.limit,signature.caps,price]
  have limits : Within [t,l,h] 15744 [15744,128,128] ↔ t ≤ 15744 ∧ l ≤ 128 ∧ h ≤ 128 := by
    change span [t,l,h] ≤ 15744 ∧
        (decide (t ≤ 15744) && (decide (l ≤ 128) && (decide (h ≤ 128) && true))) = true ↔ _
    simp [span]
    omega
  rw [limits]

theorem counted (times lows highs : List Word) (ht : times.length < 2^32)
    (hl : lows.length < 2^32) (hh : highs.length < 2^32) :
    (Ranges.Valid times lows highs →
      counter.provider.run [times,lows,highs] [] = (Ranges.payload times lows highs,1)) ∧
    (¬Ranges.Valid times lows highs → (counter.provider.run [times,lows,highs] []).2 = 0) :=
  Ranges.run _ signature.count signature.names signature.args times lows highs ht hl hh

theorem count_peak (times lows highs : List Word) :
    (counter.provider.pass [times,lows,highs] []).1.sink.high = min lows.length highs.length :=
  Ranges.peak _ signature.count signature.names signature.args times lows highs

private instance validDecidable (times lows highs : List Word) :
    Decidable (Ranges.Valid times lows highs) := by
  unfold Ranges.Valid Search.Sorted
  infer_instance

def decision (times lows highs : List Word) (b : Budget) : Publication :=
  if Funded times.length lows.length highs.length b then
    if Ranges.Valid times lows highs then .offer (payload times lows highs) else .invalid
  else .denied

/-- On every admitted request the first pass writes one word per pair.
Only a valid batch also needs the two octets per count. Both regions
are returned even if there is no credit or the host refuses the call. -/
theorem cells (times lows highs : List Word) (b : Budget) (calls : Nat)
    (paid : Funded times.length lows.length highs.length b) :
    let n := min lows.length highs.length
    let held := times.length + lows.length + highs.length + n +
      if Ranges.Valid times lows highs then 2*n else 0
    (pipeline.usage [times,lows,highs] [] b calls).cells = .ofGate held held := by
  have gate : pipeline.admitted (sizes [times,lows,highs]) [] b = true :=
    (admitted ..).mpr paid
  rw [Pipeline.cells_eq _ _ _ _ _ gate]
  have small := paid.1
  obtain ⟨good,bad⟩ := counted times lows highs (by omega) (by omega) (by omega)
  rw [signature.shape]
  simp only [Pipeline.passes,signature.names,List.length_cons,List.length_nil,
    List.take_succ_cons,List.drop_succ_cons,
    List.take_nil,List.drop_nil,count_peak]
  by_cases valid : Ranges.Valid times lows highs
  · obtain ⟨out,flag⟩ := Prod.mk.inj (good valid)
    simp [valid,out,flag,encoded_peak,Pipeline.Scratch.two,Ranges.payload,sizes,Nat.add_assoc]
  · have flag := bad valid
    simp only [Func.run] at flag
    simp [valid,flag,Pipeline.Scratch.single,sizes,Nat.add_assoc]

/-- The source decision covers denials, validation failures and both
host replies, with a separate exhausted-credit status. -/
theorem outcome (times lows highs : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    pipeline.run [times,lows,highs] [] b calls host =
      (decision times lows highs b).finish calls host := by
  simp only [Pipeline.run,Pipeline.publication,sizes,List.map_cons,List.map_nil,admitted,decision]
  split
  · rename_i paid
    have small := paid.1
    obtain ⟨good,bad⟩ := counted times lows highs (by omega) (by omega) (by omega)
    rw [signature.shape]
    by_cases valid : Ranges.Valid times lows highs
    · simp [valid,Pipeline.offer,Entry.offer,signature.names,good valid,encode,payload]
    · simp [valid,Pipeline.offer,Entry.offer,signature.names,bad valid]
  · rfl

theorem sent_iff (times lows highs out : List Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    ((decision times lows highs b).finish calls host).sent = some out ↔
      Funded times.length lows.length highs.length b ∧ Ranges.Valid times lows highs ∧
      0 < calls ∧ out = payload times lows highs := by
  rw [decision]
  by_cases h : Funded times.length lows.length highs.length b
  · rw [ite_eq_left h,and_iff_right h]
    by_cases valid : Ranges.Valid times lows highs
    · rw [ite_eq_left valid,and_iff_right valid]
      by_cases credit : 0 < calls <;> simp [Publication.finish,credit]
      exact eq_comm
    · simp [valid,Publication.finish]
  · simp [h,Publication.finish]

private theorem octets (xs : List Word) (ns : List Nat) (ok : decode xs = some ns) :
    ∀ x ∈ xs, x.toNat < 256 := by
  match xs with
  | [] => simp
  | [_] => contradiction
  | a :: b :: rest =>
    rw [decode] at ok
    split at ok
    · rename_i bound
      cases tail : decode rest with
      | none => simp [tail] at ok
      | some more =>
        simp [bound]
        exact octets rest more tail
    · contradiction

/-- The host may safely narrow every payload word to one byte. Each
successive high/low pair reconstructs the corresponding natural count. -/
theorem recovered {times lows highs out : List Word} {b : Budget} {calls : Nat}
    {host : List Word → Bool}
    (sent : ((decision times lows highs b).finish calls host).sent = some out) :
    out.length = 2*lows.length ∧ (∀ x ∈ out, x.toNat < 256) ∧
      decode out = some (lows.zipWith (Search.intervalCount times) highs) := by
  obtain ⟨paid,valid,_,rfl⟩ := (sent_iff ..).mp sent
  have ok := lossless times lows highs paid.1.1
  refine ⟨?_,octets _ _ ok,ok⟩
  rw [payload,length,Ranges.payload,List.length_zipWith,valid.2,Nat.min_self]

end Lorenz.Library.Telemetry
