import Proofs.AlarmsScans
import Lorenz.Stream.Repeat
import Lorenz.Stream.Preserve

/-!
# Reserving an alarm packet

The first word is a tag. A full report reserves one zero per hit.
An overflow report writes the count and immediately exits the loop.
Even an invalid request can initialize a one-word prefix.
-/
namespace Lorenz.Library.Alarms
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def limit (slots : Word) : Nat := min slots.toNat 256

def capacity : Expr := .bin .min (.var "slots") (.lit 256)

theorem capacity_eval (e : Env) : (capacity.eval e).toNat = limit (e "slots") := by
  simp [capacity,limit,Expr.eval,Expr.run,Bin.eval,BitVec.le_def]
  split <;> (try simp) <;> omega

private def writeOne : Block :=
  let stop := Block.step .stop
  let blank := Block.seq .skip (.step (.emit (.lit 0)))
  let test := Expr.bin .le (.var "i") (.var "count")
  let zeros := Block.seq .skip (.branch (.cond test) blank (.seq .skip stop))
  let count := Block.seq (.seq .skip (.step (.emit (.var "count")))) stop
  let rest := Block.seq .skip (.branch (.cond (.var "overflow")) count zeros)
  let tag := Block.seq .skip (.step (.emit (.var "overflow")))
  let first := Expr.bin .eq (.var "i") (.lit 0)
  .seq (.seq .skip (.branch (.cond first) tag rest)) (inc "i")

def reserve : Block := .repeatWord "$repeat15" capacity writeOne

private def next (o c : Word) (p : Word × List Word) : (Word × List Word) × Bool :=
  if p.1 = 0 then ((1, o :: p.2),false)
  else if o ≠ 0 then ((p.1, c :: p.2),true)
  else if p.1 ≤ c then ((p.1 + 1, 0 :: p.2),false)
  else (p,true)

private def Holding (f : Frame) (e : Env) (s : Sink) (p : Word × List Word) :=
  e "overflow" = f.env "overflow" ∧ e "count" = f.env "count" ∧
    e "i" = p.1 ∧ s.mark = 0 ∧ s.data = p.2

open scoped Fold.Steps in
private theorem one (rs : Readers) (f : Frame) :
    Repeats rs writeOne (Holding f) (next (f.env "overflow") (f.env "count")) := by
  rintro t ⟨i,ws⟩ live ⟨tag,c,index,mark,data⟩
  have pushed (x : Word) : (t.sink.push x).mark = 0 := mark
  by_cases first : i = 0#32
  · simp [writeOne,inc,next,Holding,flag,live,index,first,tag,c,pushed,data]
  by_cases over : f.env "overflow" = 0#32
  · by_cases room : i ≤ f.env "count" <;>
      simp [writeOne,inc,next,Holding,flag,live,index,first,tag,c,over,room,pushed,mark,data]
  · simp [writeOne,inc,next,Holding,flag,live,index,first,tag,c,over,pushed,data]

/-- With tag zero the count and the tag both fit. Extra fuel can
trigger a final break but cannot allocate additional packet words. -/
private theorem blanks (c : Word) (small : c.toNat < 256) (fuel : Nat)
    (i : Word) (ws : List Word) (bound : i.toNat ≤ c.toNat + 1)
    (enough : c.toNat + 1 ≤ fuel + i.toNat) :
    (repeatUntil (next 0 c) fuel (i,ws)).2 =
      List.replicate (c.toNat + 1 - i.toNat) 0 ++ ws := by
  induction fuel generalizing i ws with
  | zero =>
    rw [show c.toNat + 1 - i.toNat = 0 by omega]
    rfl
  | succ fuel ih =>
    by_cases more : i ≤ c
    · have step : next 0 c (i,ws) = ((i+1,0::ws),false) := by
        by_cases z : i = 0 <;> simp [next,z,more]
      have inc : (i+1).toNat = i.toNat+1 := by
        simp [Nat.mod_eq_of_lt (show i.toNat+1 < 2^32 by omega)]
      rw [BitVec.le_def] at more
      rw [repeatUntil,step,ite_eq_right (by simp),ih _ _ (by omega) (by omega)]
      rw [show c.toNat + 1 - i.toNat = c.toNat + 1 - (i+1).toNat + 1 by omega,
        List.replicate_succ',List.append_assoc]
      rfl
    · have positive : i ≠ 0#32 := by
        rintro rfl
        exact more (BitVec.le_def.mpr (Nat.zero_le _))
      have done : c.toNat + 1 - i.toNat = 0 := by rw [BitVec.le_def] at more; omega
      simp [repeatUntil,next,positive,more,done]

private theorem summary (c : Word) (fuel : Nat) :
    (repeatUntil (next 1 c) fuel (0,[])).2.reverse = [1,c].take fuel := by
  match fuel with
  | 0 | 1 => rfl
  | _+2 => simp [repeatUntil,next]

theorem reserve_exec (rs : Readers) (f : Frame) (live : f.stopped = false)
    (zero : f.env "i" = 0) (fresh : f.sink = .empty)
    (c : Word) (count : f.env "count" = c)
    (tag : f.env "overflow" = flag (decide (limit (f.env "slots") ≤ c.toNat))) :
    let t := exec rs reserve f
    t.env "overflow" = f.env "overflow" ∧ t.env "limit" = f.env "limit" ∧
    t.env "floor" = f.env "floor" ∧ t.stopped = false ∧ t.sink.mark = 0 ∧
    t.sink.data.reverse = if c.toNat < limit (f.env "slots") then
      List.replicate (c.toNat+1) 0 else [1,c].take (limit (f.env "slots")) := by
  have init : Holding f f.env f.sink (0,[]) := by
    rw [fresh]
    exact ⟨rfl,rfl,zero,rfl,rfl⟩
  have hide (t : Frame) x v (ok : Holding f t.env t.sink v) :
      Holding f (t.write "$repeat15" x).env t.sink v := by
    simpa [Holding,Frame.env_write] using ok
  have keep (s : Frame) (_ : s.stopped = false) :=
    writeOne.env_eq "$repeat15" rs s (by decide)
  obtain ⟨⟨o,_,_,mark,data⟩,_,active⟩ :=
    repeated (one rs f) capacity "$repeat15" hide keep f live init
  refine ⟨o,reserve.env_eq "limit" rs f (by decide),reserve.env_eq "floor" rs f (by decide),
    active,mark,?_⟩
  rw [reserve,data,capacity_eval,count,tag]
  split
  · rename_i fits
    have small : c.toNat < 256 := Nat.lt_of_lt_of_le fits (Nat.min_le_right ..)
    rw [show flag (decide (limit (f.env "slots") ≤ c.toNat)) = 0 by simp [flag, Nat.not_le.mpr fits],
      blanks c small _ _ _ (Nat.zero_le _) (by simp; omega)]
    simp
  · rename_i full
    rw [show flag (decide (limit (f.env "slots") ≤ c.toNat)) = 1 by simp [flag,Nat.le_of_not_lt full]]
    exact summary c _

end Lorenz.Library.Alarms
