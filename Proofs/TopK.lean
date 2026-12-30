import Proofs.TopKSpec
import Proofs.TopKFill
import Proofs.TopKSearch
import Proofs.TopKDescending

/-!
# The largest k readings, with no invented samples

A complete request clips k to the number of readings. The threshold
pass sends at most 512 actual samples to the ordering pass. Only the
sorted final report can spend a call credit.
-/
namespace Lorenz.Library.TopK
open Plugin Lorenz.Stream Lorenz.Stream.Fold Scalar

private def prepare : Block :=
  let floor := Block.seq .skip (.step (.assign "floor" (.lit 0)))
  .seq floor (.step (.assign "bit" (.lit 0x80000000)))

private def gather : Block := fillAfter (.seq prepare findCut)
private def valid : Expr := .bin .le (.var "requested") (.lit 512)
private def want : Expr := .bin .band (.bin .gt (.var "k") (.lit 0)) valid

private def first : Block :=
  let k := Expr.bin .min (.var "requested") (.var "len(data)")
  let start := Block.seq .skip (.step (.assign "k" k))
  .seq (.seq start (.branch (.cond want) gather .skip)) (.step (.assign "$result" valid))

private theorem checked : chain.first.provider.body = first := by kernel_rfl

private theorem gather_exec (xs : List Word) (f : Frame) (live : f.stopped = false)
    (fresh : f.sink = .empty) (small : xs.length < 2^32)
    (limit : (f.env "k").toNat ≤ 512) (size : (f.env "k").toNat ≤ xs.length) :
    let t := exec [xs] gather f
    t.output.reverse = select xs (f.env "k").toNat ∧
    t.env "requested" = f.env "requested" ∧ t.stopped = false := by
  let start := (f.write "floor" 0).write "bit" 0x80000000
  have k : start.env "k" = f.env "k" := by simp [start,Frame.env_write]
  have r : start.env "requested" = f.env "requested" := by simp [start,Frame.env_write]
  obtain ⟨floor,hk,req,sink,active⟩ := search_exec xs start live small
    (by simp [start,Frame.env_write]) (by simp [start,Frame.env_write])
  rw [k] at hk floor
  let t := exec [xs] findCut start
  have room : (better xs (t.env "floor")).length ≤ (t.env "k").toNat := by
    rw [show t.env "floor" = cutoff xs (f.env "k").toNat from floor, hk]
    exact better_le xs _ size
  obtain ⟨out,read,done⟩ := fill_exec xs t active (sink.trans fresh) small (by rw [hk]; exact limit) room
  rw [floor,hk] at out
  have seq : exec [xs] gather f = exec [xs] fill t := by
    rw [gather, fillAfter_exec _ _ _ rfl, exec_seq]
    rfl
  rw [seq]
  exact ⟨out, read.trans (req.trans r), done⟩

private theorem empty (xs : List Word) : select xs 0 = [] := by
  exact List.eq_nil_of_length_eq_zero (select_spec xs 0 (Nat.zero_le _)).1

private theorem choose_count (p : Word) (n : Nat) (small : n < 2^32) :
    (Bin.min.eval p (BitVec.ofNat 32 n)).toNat = min p.toNat n := by
  simp only [Bin.eval,BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  split
  · omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    omega

private theorem wants (f : Frame) :
    (want.eval f.env != 0) = true ↔
      0 < (f.env "k").toNat ∧ (f.env "requested").toNat ≤ 512 := by
  simp [want, valid, Expr.eval, Expr.run, Bin.eval, flag, BitVec.lt_def, BitVec.le_def]
  split <;> split <;> simp_all

private theorem branch (xs : List Word) (f : Frame) (p : Word)
    (small : xs.length < 2^32) (live : f.stopped = false) (fresh : f.sink = .empty)
    (arg : f.env "requested" = p) (len : (f.env "k").toNat = min p.toNat xs.length) :
    let t := exec [xs] (.branch (.cond want) gather .skip) f
    t.output.reverse = (if p.toNat ≤ 512 then select xs (min p.toNat xs.length) else []) ∧
      t.env "requested" = p := by
  rw [exec_if]
  split
  next yes =>
    obtain ⟨_,ok⟩ := (wants f).mp yes
    rw [arg] at ok
    obtain ⟨data,req,_⟩ := gather_exec xs f live fresh small (by omega) (by omega)
    rw [len] at data
    exact ⟨by rw [ite_eq_left ok]; exact data,req.trans arg⟩
  next no =>
    have out : f.output = [] := by rw [Frame.output,fresh]; rfl
    have miss := mt (wants f).mpr no
    rw [arg,len] at miss
    simp only [exec_skip, out, List.reverse_nil, arg, and_true]
    split
    · rw [show min p.toNat xs.length = 0 by omega, empty]
    · rfl

theorem first_run (xs : List Word) (p : Word) (small : xs.length < 2^32) :
    chain.first.provider.run [xs] [p] =
      (if p.toNat ≤ 512 then select xs (min p.toNat xs.length) else [],
       flag (decide (p.toNat ≤ 512))) := by
  have rd : chain.first.provider.readers = ["data"] := by kernel_rfl
  have args : chain.first.provider.params = ["requested"] := by kernel_rfl
  let f := Frame.start ["data"] ["requested"] [xs] [p]
  let start := f.write "k" (Bin.min.eval p (BitVec.ofNat 32 xs.length))
  have arg : start.env "requested" = p := by
    simp only [start,Frame.env_write,show ¬("requested" = "k") from by decide,ite_false]
    rfl
  have len : (start.env "k").toNat = min p.toNat xs.length := by
    simp only [start,Frame.env_write,ite_true]
    exact choose_count p xs.length small
  let t := exec [xs] (.branch (.cond want) gather .skip) start
  obtain ⟨out,req⟩ := branch xs start p small rfl rfl arg len
  unfold Func.run Func.pass Func.start
  rw [checked,rd,args]
  change ((exec [xs] first f).output.reverse,(exec [xs] first f).env "$result") = _
  have body : exec [xs] first f = t.write "$result" (valid.eval t.env) := by
    simp only [first,exec_seq,exec_step,exec_skip, Act.apply, Block.exits,
      show gather.exits = false from rfl,Bool.false_or,Bool.false_and,
      Bool.false_eq_true,ite_false]
    rfl
  rw [body,Frame.env_write,ite_eq_left rfl,output_write,out]
  change (_, Bin.le.eval (t.env "requested") 512) = _
  rw [req]
  simp [Bin.eval,BitVec.le_def]

theorem signature :
    chain.limit = 4096 ∧ chain.cut = 1 ∧ chain.splitAt = 1 ∧
    chain.readers = 1 ∧ chain.params = 1 ∧
    chain.first.provider.body.appends = true ∧ chain.last.provider.body.appends = true := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

private def Prices (c : Chain) : Prop :=
    c.first.provider.work.bill = .add (.mul (.lit 240) .size) (.lit 2655) ∧
    c.first.provider.output.bill = .capped 512 ∧
    c.last.provider.work.bill =
      .add (.mul .size (.add (.mul (.lit 11) .size) (.lit 16))) (.lit 7) ∧
    c.last.provider.output.bill = .size ∧
    c.first.provider.stepRates = none ∧ c.first.provider.widthRates = none ∧
    c.last.provider.stepRates = none ∧ c.last.provider.widthRates = none

private theorem rates : Prices chain := by
  unfold Prices
  simp only [← Prod.mk.injEq]
  kernel_rfl

/-- The second stage needs to order at most one candidate per input reading. -/
def stepsFor (n : Nat) :=
  let m := min n 512
  240*n + m*(11*m + 16) + 2668

private theorem cost (q : Chain) (one : q.cut = 1) (r : Prices q) (n : Nat) :
    q.quote [n] = ⟨stepsFor n, n + 2*min n 512, 1⟩ := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := r
  simp [Chain.quote,one,Func.costAt,Func.widthAt,amount,a,b,c,d,e,f,g,h,Loan.Bound.eval,stepsFor]
  constructor <;> omega

theorem price (n : Nat) :
    chain.quote [n] = ⟨stepsFor n, n + 2*min n 512, 1⟩ :=
  cost chain signature.2.1 rates n

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 4096 ∧ stepsFor n ≤ b.steps ∧ n + 2*min n 512 ≤ b.cells ∧ 1 ≤ b.frames

private theorem flat : chain.caps = [] := by kernel_rfl

theorem admitted (n : Nat) (b : Budget) :
    chain.admitted [n] b = true ↔ Funded n b := by
  rw [Chain.admitted_iff, signature.1, price]
  simp [Within, flat, Funded, span]

/-- The old flat reservation still buys admission at every supported size. -/
theorem covered (n : Nat) (b : Budget) (valid : n ≤ 4096)
    (work : 240*n + 2894444 ≤ b.steps) (room : n + 1024 ≤ b.cells) (frame : 1 ≤ b.frames) :
    chain.admitted [n] b = true := by
  have bill := Nat.mul_le_mul (Nat.min_le_right n 512)
    (show 11*min n 512 + 16 ≤ 11*512 + 16 by omega)
  apply (admitted _ _).mpr
  simp only [Funded,stepsFor]
  omega

def top (xs : List Word) (k : Nat) := (xs.mergeSort (fun x y => decide (y ≤ x))).take k

theorem offer (xs : List Word) (p : Word) (small : xs.length < 2^32) :
    chain.offer [xs] [p] =
      if p.toNat ≤ 512 then some (top xs p.toNat) else none := by
  obtain ⟨_,cut,splitAt,_⟩ := signature
  have size := (select_spec xs _ (Nat.min_le_right p.toNat xs.length)).1
  have len : (select xs (min p.toNat xs.length)).length < 2^32 := by omega
  by_cases ok : p.toNat ≤ 512
  · simp [Chain.offer,Entry.offer,cut,splitAt,first_run xs p small,ok,descending_run _ len,flag]
    exact result_eq xs p.toNat
  · simp [Chain.offer,Entry.offer,cut,splitAt,first_run xs p small,ok,flag]

def decision (xs : List Word) (p : Word) (b : Budget) : Publication :=
  if Funded xs.length b then
    if p.toNat ≤ 512 then .offer (top xs p.toNat) else .invalid
  else .denied

theorem outcome (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    chain.run [xs] [p] b calls host = (decision xs p b).finish calls host := by
  rw [Chain.run_publication]
  by_cases yes : Funded xs.length b
  · have small : xs.length < 2^32 := Nat.lt_of_le_of_lt yes.1 (by decide)
    by_cases valid : p.toNat ≤ 512 <;>
      simp [Chain.publication,sizes,admitted,offer xs p small,valid,decision]
  · simp [Chain.publication,sizes,admitted,yes,decision]

theorem publishes (xs ys : List Word) (p : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    ((decision xs p b).finish calls host).sent = some ys ↔
      Funded xs.length b ∧ p.toNat ≤ 512 ∧ 0 < calls ∧ ys = top xs p.toNat := by
  rw [decision]
  by_cases h : Funded xs.length b
  · rw [ite_eq_left h,and_iff_right h]
    by_cases ok : p.toNat ≤ 512
    · rw [ite_eq_left ok,and_iff_right ok]
      by_cases credit : 0 < calls <;> simp [Publication.finish,credit]
      exact eq_comm
    · simp [ok,Publication.finish]
  · simp [h,Publication.finish]

/-- Invalid k is rejected before the first scratch word. On success
the producer fills exactly the prefix the consumer must order. -/
def used (n : Nat) (p : Word) := if p.toNat ≤ 512 then min p.toNat n else 0

theorem used_le (n : Nat) (p : Word) : used n p ≤ n ∧ used n p ≤ 512 := by
  unfold used
  split <;> omega

theorem middle_length (xs : List Word) (p : Word) (small : xs.length < 2^32) :
    (chain.first.provider.run [xs] [p]).1.length = used xs.length p := by
  rw [first_run xs p small]
  by_cases ok : p.toNat ≤ 512
  · simpa [used,ok] using (select_spec xs _ (Nat.min_le_right p.toNat xs.length)).1
  · simp [used,ok]

/-- Count live readers and both scratch regions, including rejected
requests. The first stage produces no candidates when k is invalid. -/
theorem cells (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (paid : Funded xs.length b) :
    let held := xs.length + 2 * used xs.length p
    (chain.usage [xs] [p] b calls).cells = .ofGate held held := by
  obtain ⟨_,cut,splitAt,_,_,a,z⟩ := signature
  have ok : chain.admitted (sizes [xs]) b = true := (admitted _ _).mpr paid
  have small : xs.length < 2^32 := Nat.lt_of_le_of_lt paid.1 (by decide)
  have first := first_run xs p small
  obtain ⟨data,valid⟩ := Prod.mk.inj first
  have size := (select_spec xs _ (Nat.min_le_right p.toNat xs.length)).1
  have len : (select xs (min p.toNat xs.length)).length < 2^32 := by omega
  have ordered := (order_spec (select xs (min p.toNat xs.length))).1.length_eq
  rw [chain.cells_eq _ _ _ _ ok]
  simp only [cut,splitAt,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    Func.peak_eq _ _ _ a,Func.peak_eq _ _ _ z,first,valid,data]
  by_cases within : p.toNat ≤ 512
  · simp [within,flag,descending_run _ len,ordered,size,used,sizes,Nat.two_mul,Nat.add_assoc]
  · simp [within,flag,used,sizes]

end Lorenz.Library.TopK
