import Proofs.TopKSource

/-!
# Descending enumeration of the selected readings

The inner scan counts the copies of the current cap and finds its
strict predecessor. The outer scan emits one word per visit. Its
`used` register counts copies already emitted at this cap, so the
first cap can be the maximum word even if the input contains it.
-/
namespace Lorenz.Library.TopK
open Lorenz.Stream Lorenz.Stream.Fold Scalar

private def inspectWord : Block :=
  .seq .skip (.branch (.cond (.bin .lt (.var "x") (.var "cap")))
    (.seq .skip (.step (.assign "winner" (.bin .max (.var "winner") (.var "x")))))
    (.seq .skip (.step (.assign "count" (.bin .add (.var "count")
      (.bin .eq (.var "x") (.var "cap")))))))

private def pick : Block :=
  let keep := Block.seq .skip (.step (.assign "used" (.bin .add (.var "used") (.lit 1))))
  let move := Block.seq (.seq .skip (.step (.assign "cap" (.var "winner"))))
    (.step (.assign "used" (.lit 1)))
  .branch (.cond (.bin .gt (.var "count") (.var "used"))) keep move

private def send : Block := .step (.emit (.var "cap"))

private def outer : Block :=
  let init := Block.seq (.seq .skip (.step (.assign "winner" (.lit 0))))
    (.step (.assign "count" (.lit 0)))
  let find := Block.seq init (.scan (.each 0 "x") inspectWord)
  .seq (.seq find pick) send

private def descending : Block :=
  let init := Block.seq (.seq .skip (.step (.assign "cap" (.lit 0xffffffff))))
    (.step (.assign "used" (.lit 0)))
  .seq (.seq init (.scan (.each 0 "slot") outer)) (.step (.assign "$result" (.lit 1)))

private theorem checked : chain.last.provider.body = descending := by kernel_rfl

private def Tracks (c : Word) (u : Nat) (out : List Word) (env : Env) (s : Sink)
    (state : Word × Nat) : Prop :=
  env "cap" = c ∧ (env "used").toNat = u ∧ s.data = out ∧
  env "winner" = state.1 ∧ env "count" = BitVec.ofNat 32 state.2

private def inspectStep (c : Word) (state : Word × Nat) (x : Word) : (Word × Nat) × Bool :=
  ((if x < c then max state.1 x else state.1, if x = c then state.2 + 1 else state.2),false)

open scoped Fold.Steps in
private theorem inspect_visit (xs : List Word) (c : Word) (u : Nat) (out : List Word) :
    ImplementsUntil [xs] "x" inspectWord (Tracks c u out) (inspectStep c) := by
  rintro f ⟨winner,n⟩ x k live ⟨cap,used,data,win,num⟩
  change f.env "winner" = winner at win
  change f.env "count" = BitVec.ofNat 32 n at num
  by_cases eq : x = c
  · subst x
    simp [inspectWord,Tracks,inspectStep,flag,BitVec.ofNat_add, *]
  by_cases lt : x < c <;>
    simp [inspectWord,Tracks,inspectStep,flag, *]
  rfl

private theorem inspected (xs : List Word) (c w : Word) (n : Nat) :
    foldUntil (inspectStep c) (w,n) xs =
      (xs.foldl (fun b x => if x < c then max b x else b) w, n + xs.count c) := by
  induction xs generalizing w n with
  | nil => simp [foldUntil]
  | cons x xs ih =>
    by_cases eq : x = c <;> simp [foldUntil,inspectStep,ih,eq,Nat.add_assoc,
      Nat.add_comm]

private structure Position where
  cap : Word
  used : Nat
  out : List Word

private def Holds (env : Env) (s : Sink) (p : Position) : Prop :=
  env "cap" = p.cap ∧ (env "used").toNat = p.used ∧ s.data = p.out

private def next (xs : List Word) (p : Position) (_ : Word) : Position × Bool :=
  let q := choose xs p.cap p.used
  (⟨q.1,q.2,q.1 :: p.out⟩,false)

/- At most the size of the reader is counted. The counter of emitted
copies increases only when strictly below that count. -/
open scoped Fold.Steps in
private theorem publish_step (xs : List Word) (small : xs.length < 2^32)
    (f : Frame) (p : Position) (x : Word) (live : f.stopped = false)
    (h : Tracks p.cap p.used p.out f.env f.sink (lower xs p.cap, xs.count p.cap)) :
    let t := exec [xs] send (exec [xs] pick f)
    Holds t.env t.sink (next xs p x).1 ∧ t.cursors = f.cursors ∧ t.stopped = false := by
  obtain ⟨cap,used,data,win,num⟩ := h
  change f.env "winner" = lower xs p.cap at win
  change f.env "count" = BitVec.ofNat 32 (xs.count p.cap) at num
  have lim : xs.count p.cap < 2^32 := Nat.lt_of_le_of_lt List.count_le_length small
  have test : f.env "used" < f.env "count" ↔ p.used < xs.count p.cap := by
    simp [BitVec.lt_def,used,num,Nat.mod_eq_of_lt lim]
  by_cases more : p.used < xs.count p.cap
  · have lt := test.mpr more
    have inc : p.used + 1 < 2^32 := by omega
    simp [send,pick,flag,lt,Holds,next,choose,more,live,data,cap,BitVec.toNat_add,
      used,Nat.mod_eq_of_lt inc]
  · have lt := mt test.mp more
    simp [send,pick,flag,lt,Holds,next,choose,more,live,data,win]

private theorem outer_visit (xs : List Word) (small : xs.length < 2^32) :
    ImplementsUntil [xs] "slot" outer Holds (next xs) := by
  rintro f p x k live ⟨cap,used,data⟩
  let start := ((f.write "slot" x).write "winner" 0).write "count" 0
  let t := exec [xs] (.scan (.each 0 "x") inspectWord) start
  have init : Tracks p.cap p.used p.out start.env start.sink (0,0) := by
    simp [Tracks,start,Frame.env_write,sink_write,cap,used,data]
  have run := scannedUntil (inspect_visit xs p.cap p.used p.out) 0 start 0 live init
  have state : Tracks p.cap p.used p.out t.env t.sink (lower xs p.cap,xs.count p.cap) := by
    have h := run.1
    change Tracks _ _ _ t.env t.sink (foldUntil (inspectStep p.cap) (0,0) xs) at h
    rwa [inspected, Nat.zero_add] at h
  obtain ⟨inv,cur,active⟩ := publish_step xs small t p x run.2.2 state
  simp only [outer,exec_eq,exec_seq,exec_skip,exec_step,Act.apply,Expr.eval,Expr.run,
    Block.exits, Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]
  exact ⟨inv, cur.trans run.2.1, active⟩

private theorem collected (xs slots : List Word) (p : Position) :
    (foldUntil (next xs) p slots).out.reverse = p.out.reverse ++ emit xs slots.length p.cap p.used := by
  induction slots generalizing p with
  | nil => simp [foldUntil,emit]
  | cons x slots ih =>
    simp [foldUntil,next,ih,emit]

private theorem computed (xs : List Word) (small : xs.length < 2^32)
    (f : Frame) (empty : f.sink = .empty) (active : f.stopped = false) :
    let t := exec [xs] descending f
    (t.output.reverse, t.env "$result") = (order xs,1) := by
  let start := (f.write "cap" 0xffffffff).write "used" 0
  let t := exec [xs] (.scan (.each 0 "slot") outer) start
  let initial : Position := ⟨0xffffffff,0,[]⟩
  have init : Holds start.env start.sink initial := by
    simp [Holds,start,initial,Frame.env_write,sink_write,empty]
  have run := scannedUntil (outer_visit xs small) 0 start 0 active init
  have data : t.sink.data.reverse = order xs := by
    have h : t.sink.data = (foldUntil (next xs) initial xs).out := run.1.2.2
    rw [h,collected]
    rfl
  simp only [descending,exec_seq,exec_skip,exec_step,Act.apply,Expr.eval,Expr.run,
    Block.exits, Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]
  change (t.sink.data.reverse, (t.write "$result" 1).env "$result") = _
  rw [data,Frame.env_write,ite_eq_left rfl]

/-- The actual second stage, including the client's constant acceptance
predicate, returns every selected copy in the order prescribed by the model. -/
theorem descending_run (xs : List Word) (small : xs.length < 2^32) :
    chain.last.provider.run [xs] [] = (order xs,1) := by
  unfold Func.run Func.pass
  rw [checked]
  exact computed xs small _ rfl rfl

end Lorenz.Library.TopK
