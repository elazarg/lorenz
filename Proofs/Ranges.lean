import Proofs.SearchPrice
import Lorenz.Stream.Fold
import Lorenz.Stream.Until
import Lorenz.Stream.Append
import Lorenz.Plugin.Publication

/-! Validate a timestamp sequence, then call the search library once per
pair of bounds. The whole batch has one validity flag. -/
namespace Lorenz.Library.Ranges
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def query : ReadCall where
  reader := 0
  func := Search.api.closedIntervalCount
  args := .cons (.var "a") (.cons (.var "b") .nil)
  dest := "count"
  immutable := Search.readOnly.2.2.1
  single := by kernel_rfl
  word := by kernel_rfl

/-- Evaluating two register arguments and entering the loan takes three
steps. Its published reservation is exact, even on invalid input. -/
theorem query_charge (rs : Readers) (f : Frame) :
    let times := readAt rs 0
    query.cost rs = 8 * Loan.bits times.length + 32 ∧
    (Usage.tick (query.args.cost + 1)).seq
      (query.func.execute times [] (query.args.run f.env).1).2 = Usage.tick (query.cost rs) := by
  let times := readAt rs 0
  have price : query.cost rs = 8 * Loan.bits times.length + 32 := by
    rw [ReadCall.cost,ReadCall.bill,Loan.Bound.eval_plus]
    have exactCost := (Search.prices (readAt rs 0).length).2.2.1
    unfold Loan.Func.cost at exactCost
    simp only [query,exactCost,Args.cost,Expr.cost,Loan.Bound.eval,times]
    omega
  refine ⟨price,?_⟩
  rw [price]
  simp only [query,Args.cost,Expr.cost]
  rw [(Search.execute_prices (readAt rs 0) _).2.2.1, Usage.tick_seq]
  apply congrArg Usage.tick
  unfold times
  omega

private def init : Block :=
  .seq (.seq .skip (.step (.assign "valid" (.bin .eq (.var "len(lows)") (.var "len(highs)")))))
    (.step (.assign "prev" (.lit 0)))

private def checkTime : Block :=
  let bad := Block.seq (.seq .skip (.step (.assign "valid" (.lit 0)))) (.step .stop)
  let guardTime := Block.branch (.cond (.bin .lt (.var "t") (.var "prev"))) bad .skip
  .seq (.seq .skip guardTime) (.step (.assign "prev" (.var "t")))

private def countPair : Block :=
  .seq (.seq .skip (.call query)) (.step (.emit (.var "count")))

def body : Block :=
  let checked := Block.seq init (.scan (.each 0 "t") checkTime)
  let ready := Block.seq checked (.step (.assign "count" (.lit 0)))
  .seq (.seq ready (.scan (.zip 1 2 "a" "b") countPair)) (.step (.assign "$result" (.var "valid")))

def Valid (times lows highs : List Word) : Prop :=
  Search.Sorted times ∧ lows.length = highs.length

def payload (times lows highs : List Word) : List Word :=
  List.zipWith (fun a b => BitVec.ofNat 32 (Search.intervalCount times a b)) lows highs

/-- The test compares unsigned timestamps. A failure clears the validity
flag and breaks only the timestamp scan. -/
private def check (state : Word × Word) (t : Word) : (Word × Word) × Bool :=
  if t.toNat < state.1.toNat then ((state.1,0),true) else ((t,state.2),false)

private def Watching (e : Env) (s : Sink) (state : Word × Word) : Prop :=
  e "prev" = state.1 ∧ e "valid" = state.2 ∧ s.data = []

open scoped Fold.Steps in
private theorem check_step (rs : Readers) :
    ImplementsUntil rs "t" checkTime Watching check := by
  rintro f ⟨prev,valid⟩ t k live ⟨last,flagged,empty⟩
  change f.env "prev" = prev at last
  change f.env "valid" = valid at flagged
  by_cases lt : t.toNat < prev.toNat <;>
    simp [Watching,checkTime,check,flag,BitVec.lt_def,last,flagged,empty,live,lt]

private theorem ordered (p t : Word) (ts : List Word) :
    Search.Sorted (p :: t :: ts) ↔ p.toNat ≤ t.toNat ∧ Search.Sorted (t :: ts) := by
  rw [Search.Sorted,List.pairwise_cons]
  constructor
  · rintro ⟨least,tail⟩
    exact ⟨least t (by simp),tail⟩
  · rintro ⟨le,tail⟩
    refine ⟨fun x hx => ?_,tail⟩
    rcases List.mem_cons.mp hx with rfl | mem
    · exact le
    · exact Nat.le_trans le ((List.pairwise_cons.mp tail).1 x mem)

private theorem validated (times : List Word) (prev valid : Word) :
    (Search.Sorted (prev :: times) → (foldUntil check (prev,valid) times).2 = valid) ∧
    (¬Search.Sorted (prev :: times) → (foldUntil check (prev,valid) times).2 = 0) := by
  induction times generalizing prev with
  | nil => simp [Search.Sorted,foldUntil]
  | cons t ts ih =>
    by_cases lt : t.toNat < prev.toNat
    · simp [ordered,foldUntil,check,lt,Nat.not_le_of_gt lt]
    simpa [ordered,foldUntil,check,lt,Nat.le_of_not_gt lt] using ih t

private def loanCount (times : List Word) (a b : Word) : Word :=
  (Search.api.closedIntervalCount.run times [] [a,b]).2

private def send (times : List Word) (s : Registers) (pair : Word × Word) : Registers :=
  (s.1,loanCount times pair.1 pair.2 :: s.2)

private theorem count_step (times lows highs : List Word) :
    ImplementsZip [times,lows,highs] "a" "b" countPair (register "valid") (send times) := by
  intro f a b k
  let frame := (f.write "a" a).write "b" b
  have call : query.apply [times,lows,highs] frame = frame.write "count" (loanCount times a b) := by
    have args : (query.args.run frame.env).1 = [a,b] := by
      simp [query,Args.run,Expr.run,frame,Frame.env_write]
    rw [ReadCall.apply,args]
    simp only [query,loanCount,readAt,List.getElem?_cons_zero, Option.getD_some]
  unfold frame at call
  simp only [countPair,Block.code,Block.exits,guardRunning,Bool.false_or,Bool.false_eq_true,
    ite_false,Prog.run,Prog.thenRun,sem,Act.apply,call,Expr.eval,Expr.run]
  simp [observe,register,send,output_push,Frame.env_write,env_mk,output_write,cursors_write]

private theorem collected (times lows highs : List Word) (s : Registers) :
    (lows.zip highs).foldl (send times) s =
      (s.1,(lows.zipWith (loanCount times) highs).reverse ++ s.2) := by
  induction lows generalizing highs s with
  | nil => simp
  | cons a lows ih =>
    cases highs with
    | nil => simp
    | cons b highs => simp [ih,send]

private def sameLength (lows highs : List Word) : Word :=
  flag (BitVec.ofNat 32 lows.length == BitVec.ofNat 32 highs.length)

/-- Even a rejected batch computes a private report for the paired bounds.
The validation scan suppresses publication through its return word. -/
private theorem computed (f : Stream.Func) (hbody : f.body = body)
    (readers : f.readers = ["times","lows","highs"]) (params : f.params = [])
    (times lows highs : List Word) :
    f.run [times,lows,highs] [] = (lows.zipWith (loanCount times) highs,
      (foldUntil check (0,sameLength lows highs) times).2) := by
  let rs := [times,lows,highs]
  let start := exec rs init (f.start rs [])
  let checked := exec rs (.scan (.each 0 "t") checkTime) start
  have ready : Watching start.env start.sink (0,sameLength lows highs) := by
    simp only [start,init,exec_seq,exec_skip,exec_step,Block.exits,Bool.false_or,
      Bool.false_and,Bool.false_eq_true,ite_false,Act.apply,Expr.eval,Expr.run,Bin.eval,
      Func.start,readers,params,Watching]
    simp [Frame.env_write,sink_write]
    exact ⟨rfl,rfl⟩
  have scan := scannedUntil (check_step rs) 0 start 0 rfl ready
  let flag := (foldUntil check (0,sameLength lows highs) times).2
  have valid : checked.env "valid" = flag := scan.1.2.1
  have empty : checked.output = [] := scan.1.2.2
  let state := checked.write "count" 0
  let out := exec rs (.scan (.zip 1 2 "a" "b") countPair) state
  have paired : (out.env "valid",out.output) =
      (lows.zip highs).foldl (send times) (state.env "valid",state.output) :=
    scannedZip (count_step times lows highs) rfl 1 2 state 0
  rw [collected] at paired
  have done : out.env "valid" = flag ∧
      out.output = (lows.zipWith (loanCount times) highs).reverse := by
    simpa [state,Frame.env_write,valid,output_write,empty] using paired
  unfold Func.run Func.pass
  rw [hbody]
  change ((exec rs body (f.start rs [])).output.reverse,
      (exec rs body (f.start rs [])).env "$result") = _
  simp only [body,exec_seq,exec_step,Act.apply,Expr.eval,Expr.run,Block.exits]
  change ((out.write "$result" (out.env "valid")).output.reverse,
      (out.write "$result" (out.env "valid")).env "$result") = _
  rw [Frame.env_write,ite_eq_left rfl,output_write,done.1,done.2,List.reverse_reverse]

/-- One private output word for every complete query. Neither an invalid
ordering nor a missing endpoint can increase the number of writes. -/
theorem peak (f : Stream.Func) (hbody : f.body = body)
    (readers : f.readers = ["times","lows","highs"]) (params : f.params = [])
    (times lows highs : List Word) :
    (f.pass [times,lows,highs] []).1.sink.high = min lows.length highs.length := by
  rw [f.peak_eq _ _ (by rw [hbody]; rfl),computed f hbody readers params]
  exact List.length_zipWith

private theorem results (times : List Word) (sorted : Search.Sorted times)
    (fits : times.length < 2^32) :
    loanCount times = fun a b => BitVec.ofNat 32 (Search.intervalCount times a b) := by
  funext a b
  have counted := (Search.closed_interval_count fits (sorted.lower a) (sorted.upper b)).2
  have small : Search.intervalCount times a b < 2^32 :=
    Nat.lt_of_le_of_lt List.countP_le_length fits
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  exact counted

/-- When the three lengths fit in words, validation rejects exactly the
malformed requests. Valid requests return all the closed interval counts. -/
theorem run (f : Stream.Func) (hbody : f.body = body)
    (readers : f.readers = ["times","lows","highs"]) (params : f.params = [])
    (times lows highs : List Word) (ht : times.length < 2^32)
    (hl : lows.length < 2^32) (hh : highs.length < 2^32) :
    (Valid times lows highs → f.run [times,lows,highs] [] = (payload times lows highs,1)) ∧
    (¬Valid times lows highs → (f.run [times,lows,highs] []).2 = 0) := by
  rw [computed f hbody readers params]
  have checked := validated times 0 (sameLength lows highs)
  have headed : Search.Sorted (0 :: times) ↔ Search.Sorted times := by
    simp [Search.Sorted,List.pairwise_cons]
  rw [headed] at checked
  have lengthTest : sameLength lows highs = (if lows.length = highs.length then 1 else 0) := by
    simp [sameLength,flag,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh]
  constructor
  · rintro ⟨sorted,len⟩
    rw [results times sorted ht,checked.1 sorted,lengthTest,ite_eq_left len]
    rfl
  · intro invalid
    by_cases sorted : Search.Sorted times
    · have diff : lows.length ≠ highs.length := fun h => invalid ⟨sorted,h⟩
      rw [checked.1 sorted,lengthTest,ite_eq_right diff]
    exact checked.2 sorted

/-- After admission, a valid batch with no queries offers an empty list.
An invalid batch cannot propose a report to the host. -/
theorem offer_iff (e : Plugin.Entry) (hbody : e.provider.body = body)
    (readers : e.provider.readers = ["times","lows","highs"]) (params : e.provider.params = [])
    (times lows highs out : List Word) (ht : times.length < 2^32)
    (hl : lows.length < 2^32) (hh : highs.length < 2^32) :
    e.offer [times,lows,highs] [] = some out ↔
      Valid times lows highs ∧ out = payload times lows highs := by
  obtain ⟨good,bad⟩ := run _ hbody readers params times lows highs ht hl hh
  by_cases valid : Valid times lows highs
  · simp [Plugin.Entry.offer,good valid,valid,eq_comm]
  · simp [Plugin.Entry.offer,bad valid,valid]

end Lorenz.Library.Ranges
