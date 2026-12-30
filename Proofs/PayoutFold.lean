import Proofs.PayoutStep
import Proofs.PayoutModel

/-!
# From one word to a complete batch

`outer_visit` relates the provider's registers and scratch sink to an
account after each word. `simulated` consumes two visits per complete
record and uses the fact that failure cannot be undone.
-/
namespace Lorenz.Library.Payout
open Lorenz.Stream Lorenz.Stream.Fold Scalar Batch

/-- The original tracks the paid amount, the optimized source the remaining allowance. -/
structure Account where
  pos : Word
  valid : Word
  left : Word
  first : Bool
  sum : Word
  sink : Sink

def RepresentsAccount (fast : Bool) (control : Word) (e : Env) (s : Sink) (a : Account) : Prop :=
  e "position" = a.pos ∧ e "valid" = a.valid ∧
  (if fast then e "left" else control - e "total") = a.left ∧
  e "control" = control ∧ e "first" = flag a.first ∧ (a.first → e "sum" = a.sum) ∧ s = a.sink

def onKey (fast : Bool) (batch policy : List Word) (a : Account) (x : Word) : Account × Bool :=
  let own := firstAt x a.pos 0 batch
  let total := amount x batch
  let failed := (!fast || own) && invalid total ((firstCap x policy).getD 0)
  let stop := fast && failed
  ({ a with
     first := own
     sum := total
     valid := if failed then 0 else a.valid
     sink := if own && !stop then a.sink.push x else a.sink},stop)

def onAmount (fast : Bool) (a : Account) (x : Word) : Account × Bool :=
  let bad := (flag (x == 0) ||| flag (x > a.left)) != 0
  let stop := fast && bad
  ({ a with
    valid := if bad then 0 else a.valid
    left := if bad then a.left else a.left - x
    sink := if a.first && !stop then a.sink.push a.sum else a.sink},stop)

private def Agrees (fast : Bool) (control : Word) (f t : Frame) (r : Account × Bool) : Prop :=
  RepresentsAccount fast control t.env t.sink r.1 ∧ t.cursors = f.cursors ∧ t.stopped = r.2

private theorem key (fast : Bool) (batch policy : List Word) (control : Word)
    (f : Frame) (a : Account) (x : Word) (live : f.stopped = false)
    (h : RepresentsAccount fast control f.env f.sink a) :
    Agrees fast control f (exec [batch,policy] (keyPart fast) (f.write "x" x))
      (onKey fast batch policy a x) := by
  obtain ⟨pos,valid,balance,ctrl,_,_,sink⟩ := h
  have facts := key_correct fast batch policy (f.write "x" x) 0 live
  simp only [exec_eq] at facts
  obtain ⟨first,sum,valid',halt,cur,out,keep⟩ := facts
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,cur,?_⟩
  · exact (keep "position" (by decide)).trans (by simp [Frame.env_write,pos,onKey])
  · simpa [onKey,Frame.env_write,valid,pos] using valid'
  · rw [keep "left" (by decide),keep "total" (by decide)]
    simpa [onKey,Frame.env_write] using balance
  · exact (keep "control" (by decide)).trans (by simp [Frame.env_write,ctrl])
  · simpa [onKey,Frame.env_write,pos] using first
  · simpa [onKey,Frame.env_write,pos] using sum
  · simpa [onKey,Frame.env_write,pos,sink_write,sink] using out
  · simpa [onKey,Frame.env_write,pos] using halt

open scoped Fold.Steps in
private theorem payment (fast : Bool) (rs : Readers) (control : Word)
    (f : Frame) (a : Account) (x : Word) (live : f.stopped = false)
    (h : RepresentsAccount fast control f.env f.sink a) :
    Agrees fast control f (exec rs (amountPart fast) (f.write "x" x)) (onAmount fast a x) := by
  obtain ⟨pos,valid,balance,ctrl,first,sum,sink⟩ := h
  cases fast <;> cases own : a.first
  all_goals
    simp [own,flag] at first sum
    simp only [Bool.false_eq_true,ite_false,ite_true] at balance
    by_cases zero : x = 0#32 <;> by_cases over : a.left < x
  all_goals
    first | have le := BitVec.not_lt.mp over | have le := BitVec.not_le.mpr over
    simp [← BitVec.sub_sub,amountPart,Agrees,RepresentsAccount,onAmount,flag, *]

private def count (fast : Bool) (r : Account × Bool) : Account × Bool :=
  let (a,stopped) := r
  (if fast && stopped then a else {a with pos := a.pos + 1}, stopped)

def visitWord (fast : Bool) (batch policy : List Word) (a : Account) (x : Word) :
    Account × Bool :=
  count fast (if a.pos &&& 1#32 = 0#32 then onKey fast batch policy a x else onAmount fast a x)

private def bump (fast : Bool) (f : Frame) :=
  if fast && f.stopped then f else f.write "position" (f.env "position" + 1)

private theorem bump_ok {fast control f t r} (h : Agrees fast control f t r) :
    Agrees fast control f (bump fast t) (count fast r) := by
  obtain ⟨a,stopped⟩ := r
  obtain ⟨inv,cursor,stop⟩ := h
  simp only [bump,count,stop]
  split
  · exact ⟨inv,cursor,stop⟩
  refine ⟨?_,cursor,stop⟩
  simpa [RepresentsAccount,Frame.env_write,sink_write] using inv

open scoped Fold.Steps in
private theorem one_word (rs : Readers) (fast : Bool) (f : Frame) :
    exec rs (outer fast) f =
      bump fast (if f.env "position" &&& 1#32 = 0#32 then exec rs (keyPart fast) f
        else exec rs (amountPart fast) f) := by
  have exits : ((amountPart fast).exits || (keyPart fast).exits) = fast := by
    cases fast <;> rfl
  simp [outer_eq,exits,bump]

theorem outer_visit (fast : Bool) (batch policy : List Word) (control : Word) :
    ImplementsUntil [batch,policy] "x" (outer fast) (RepresentsAccount fast control)
      (visitWord fast batch policy) := by
  intro f a x k live inv
  simp only [exec_eq,one_word,visitWord,Frame.env_write,ite_eq_right (show "position" ≠ "x" by decide),
    inv.1]
  split
  · exact bump_ok (key fast batch policy control f a x live inv)
  · exact bump_ok (payment fast [batch,policy] control f a x live inv)

/-- A successful return selects the sink contents as a candidate for publication. -/
def settle (a : Account) : Option (List Word) :=
  if (a.valid &&& flag (a.left == 0)) != 0 then some a.sink.data.reverse else none

private theorem count_valid (fast : Bool) (r : Account × Bool) :
    (count fast r).1.valid = r.1.valid := by
  simp only [count]
  split <;> rfl

private theorem still_invalid (fast : Bool) (batch policy : List Word) (a : Account)
    (bad : a.valid = 0) (x : Word) : (visitWord fast batch policy a x).1.valid = 0 := by
  rw [visitWord,count_valid]
  split <;> simp [onKey,onAmount,bad]

private theorem rejected (fast : Bool) (batch policy xs : List Word) (a : Account)
    (bad : a.valid = 0) : settle (foldUntil (visitWord fast batch policy) a xs) = none := by
  induction xs generalizing a with
  | nil => simp [foldUntil,settle,bad]
  | cons x xs ih =>
    rw [foldUntil]
    have fail := still_invalid fast batch policy a bad x
    dsimp only
    split
    · simp [settle,fail]
    · exact ih _ fail

private theorem rejected_step (fast : Bool) (batch policy xs : List Word) (a : Account) (x : Word)
    (bad : (visitWord fast batch policy a x).1.valid = 0) :
    settle (foldUntil (visitWord fast batch policy) a (x::xs)) = none := by
  rw [foldUntil]
  dsimp only
  split
  · simp [settle,bad]
  · exact rejected fast batch policy xs _ bad

private theorem keycheck (fast own : Bool) (sum cap : Word) :
    ((!fast || own) && invalid sum cap) = false ↔
      ((fast = false ∨ own = true) → cap ≠ 0 ∧ sum ≤ cap) := by
  simp [invalid,flag]

private theorem valid_amount (x left : Word) :
    ((flag (x == 0) ||| flag (x > left)) != 0) = false ↔ x ≠ 0 ∧ x ≤ left := by
  simp [flag]

private def keyState (a : Account) (x total : Word) (own : Bool) :=
  { a with pos := a.pos + 1, first := own, sum := total,
           sink := if own then a.sink.push x else a.sink }

private def amountState (a : Account) (x : Word) :=
  { a with pos := a.pos + 1, left := a.left - x,
           sink := if a.first then a.sink.push a.sum else a.sink }

private theorem key_case (fast : Bool) (batch policy : List Word) (a : Account) (x : Word)
    (even : a.pos &&& 1#32 = 0#32) :
    let own := firstAt x a.pos 0 batch
    let total := amount x batch
    let cap := (firstCap x policy).getD 0
    let t := visitWord fast batch policy a x
    if (fast = false ∨ own = true) → cap ≠ 0 ∧ total ≤ cap then
      t = (keyState a x total own,false)
    else t.1.valid = 0 := by
  dsimp only
  rw [visitWord,ite_eq_left even]
  split
  · rename_i good
    have pass := (keycheck _ _ _ _).mpr good
    simp only [onKey,pass,count,keyState]
    simp
  · rename_i bad
    have fail := Bool.ne_false_iff.mp (mt (keycheck _ _ _ _).mp bad)
    rw [count_valid]
    simp only [onKey,fail,ite_true]

private theorem amount_case (fast : Bool) (batch policy : List Word) (a : Account) (x : Word)
    (odd : a.pos &&& 1#32 ≠ 0#32) :
    let t := visitWord fast batch policy a x
    if x ≠ 0 ∧ x ≤ a.left then t = (amountState a x,false) else t.1.valid = 0 := by
  dsimp only
  rw [visitWord,ite_eq_right odd]
  split
  · rename_i good
    have pass := (valid_amount _ _).mpr good
    simp only [onAmount,pass,count,amountState]
    simp
  · rename_i bad
    have fail := Bool.ne_false_iff.mp (mt (valid_amount _ _).mp bad)
    rw [count_valid]
    simp only [onAmount,fail,ite_true]

private theorem pairs (fast : Bool) (batch policy xs : List Word) (a : Account)
    (even : a.pos &&& 1#32 = 0#32) (size : xs.length % 2 = 0) (valid : a.valid = 1#32) :
    settle (foldUntil (visitWord fast batch policy) a xs) =
      (payoutFrom fast batch policy a.pos a.left xs).map (a.sink.data.reverse ++ ·) := by
  match xs with
  | [] => by_cases h : a.left = 0#32 <;> simp [settle,foldUntil,payoutFrom,valid,h,flag]
  | [_] => simp at size
  | key :: x :: tail =>
    let own := firstAt key a.pos 0 batch
    let sum := amount key batch
    let b := keyState a key sum own
    let c := amountState b x
    have k := key_case fast batch policy a key even
    dsimp only at k
    rw [payoutFrom]
    dsimp only
    split at k
    · rename_i allowed
      rw [foldUntil,k]
      change settle (foldUntil (visitWord fast batch policy) b (x::tail)) = _
      have v := amount_case fast batch policy b x (odd even)
      dsimp only at v
      split at v
      · rename_i paid
        rw [ite_eq_left ⟨paid,allowed⟩,foldUntil,v]
        change settle (foldUntil (visitWord fast batch policy) c tail) = _
        have parity : tail.length % 2 = 0 := by simp at size; omega
        rw [pairs fast batch policy tail c (even_next even) parity valid]
        cases h : firstAt key a.pos 0 batch <;>
          simp [c,b,sum,own,h,keyState,amountState,Sink.push,Function.comp_def]
      · rename_i fail
        rw [rejected_step fast batch policy tail b x v,ite_eq_right (fun ok => fail ok.1)]
        rfl
    · rename_i fail
      rw [rejected_step fast batch policy (x::tail) a key k,ite_eq_right (fun ok => fail ok.2)]
      rfl

def initial (batch policy : List Word) (control : Word) : Account :=
  ⟨0, if batch.length % 2 = 0 ∧ policy.length % 2 = 0 then 1 else 0, control, false, 0, .empty⟩

def simulate (fast : Bool) (batch policy : List Word) (control : Word) : Account :=
  foldUntil (visitWord fast batch policy) (initial batch policy control) batch

private theorem odd_batch (fast : Bool) (batch policy xs : List Word) (pos left : Word)
    (bad : xs.length % 2 ≠ 0) : payoutFrom fast batch policy pos left xs = none := by
  match xs with
  | [] => simp at bad
  | [_] => rfl
  | _ :: x :: tail =>
    have h := odd_batch fast batch policy tail (pos+1+1) (left-x) (by simp at bad; omega)
    simp only [payoutFrom,h,Option.map_none,ite_self]

theorem simulated (fast : Bool) (batch policy : List Word) (control : Word) :
    settle (simulate fast batch policy control) = payout fast batch policy control := by
  unfold simulate payout
  by_cases size : batch.length % 2 = 0
  · split
    · rename_i complete
      have good : (initial batch policy control).valid = 1#32 := by simp [initial,size,complete]
      rw [pairs fast batch policy batch _ (by simp [initial]) size good]
      simp [initial,Sink.empty]
    · rename_i bad
      exact rejected fast batch policy batch _ (by simp [initial,bad])
  · rw [rejected fast batch policy batch _ (by simp [initial,size])]
    simp only [odd_batch fast batch policy batch 0 control size,ite_self]

end Lorenz.Library.Payout
