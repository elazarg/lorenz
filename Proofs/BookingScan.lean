import Proofs.BookingVisit

/-! Apply the validation law to the three actual row schedules. Probe
at the machine word offset, including wraparound and missing fields.
This avoids any assumption about reader lengths in the equality proof. -/
namespace Lorenz.Library.Booking.Visit
open Lorenz.Stream Lorenz.Stream.Fold Scalar
open Validation (Mode)

def depth (m : Mode) := if m = .check then 15 else 14

def offset (m : Mode) := "$row" ++ toString (depth m)

def load (m : Mode) := Rows.bind 0 (offset m) (body m) 0 keys

def chunk (m : Mode) := (load m).seq (.step (.assign (offset m)
  (.bin .add (.var (offset m)) (.lit 3))))

def scan (m : Mode) := Rows.scan (depth m) 0 keys none (body m)

def fieldsAt (rs : Readers) (i : Word) : Option (Word × Word × Word) := do
  let xs := readAt rs 0
  let sku ← xs[i.toNat]?
  let stock ← xs[(i+1).toNat]?
  let reserved ← xs[(i+2).toNat]?
  return (sku,stock,reserved)

def bad (rs : Readers) (i : Word) : Bool :=
  match fieldsAt rs i with
  | some (sku,stock,reserved) => invalid sku stock reserved
  | none => false

def update (rs : Readers) (level i : Word) (out : List Word) : List Word :=
  match fieldsAt rs i with
  | some (sku,stock,reserved) => report rs level sku stock reserved out
  | none => out

private theorem load_exec (rs : Readers) (m : Mode) (f : Frame) (live : f.stopped = false) :
    let t := exec rs (load m) f
    let i := f.env (offset m)
    let fail := decide (m ≠ .process) && bad rs i
    t.cursors = f.cursors ∧ t.stopped = fail ∧ t.env "valid" = (if fail then 0 else f.env "valid") ∧
    t.sink.data = if fail || decide (m = .check) then f.sink.data
      else update rs (f.env "level") i f.sink.data := by
  have sku : offset m ≠ "b.sku" := by cases m <;> decide
  have stock : offset m ≠ "b.onHand" := by cases m <;> decide
  let i := f.env (offset m)
  simp only [load,Rows.bind,keys,Nat.reduceAdd,show (1 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 0 by decide,exec_probe,Expr.eval,Expr.run,Bin.eval,Frame.env_write,
    ← show i = f.env (offset m) from rfl,sku,stock,ite_false,ite_true,
    show BitVec.ofNat 32 1 = 1 from rfl,show BitVec.ofNat 32 2 = 2 from rfl]
  cases x : (readAt rs 0)[i.toNat]? with
  | none => simp [bad,fieldsAt,update,x,exec_skip,live]
  | some a =>
    cases y : (readAt rs 0)[(i+1).toNat]? with
    | none =>
      simp only [bad,fieldsAt,update,x,y]
      simp [exec_skip,live,stopped_write,cursors_write,sink_write,Frame.env_write]
    | some b =>
      cases z : (readAt rs 0)[(i+2).toNat]? with
      | none =>
        simp only [bad,fieldsAt,update,x,y,z]
        simp [exec_skip,live,stopped_write,cursors_write,sink_write,Frame.env_write]
      | some c =>
        let g := ((f.write "b.sku" a).write "b.onHand" b).write "b.reserved" c
        simp only [bad,fieldsAt,update,x,y,z]
        simpa [fail,g,Frame.env_write,sink_write,cursors_write]
          using body_exec rs m g live

def next (i : Word) := i + 3

private def Holds (m : Mode) (level : Word) (e : Env) (s : Sink)
    (a : Validation.State Word (List Word)) : Prop :=
  e (offset m) = a.pos ∧ e "level" = level ∧ (e "valid" != 0) = a.valid ∧ s.data = a.value

private theorem repeats (rs : Readers) (m : Mode) (level : Word) :
    Repeats rs (chunk m) (Holds m level)
      (Validation.step next (bad rs) (update rs level) m) := by
  rintro f ⟨i,b,v⟩ live ⟨rfl,lvl,rfl,rfl⟩
  let t := exec rs (load m) f
  have stops : ((load m).exits && t.stopped) = t.stopped := by
    cases halt : t.stopped with
    | false => exact Bool.and_false _
    | true => rw [(load m).exits_of_stopped rs f 0 live halt]; rfl
  have pos : t.env (offset m) = f.env (offset m) := Block.env_eq _ _ _ _ (by cases m <;> decide)
  have constant : t.env "level" = level :=
    (Block.env_eq "level" (load m) rs f (by cases m <;> decide)).trans lvl
  have fresh : "level" ≠ offset m := by cases m <;> decide
  have keep : "valid" ≠ offset m := by cases m <;> decide
  obtain ⟨cursor,stopped,valid,out⟩ := load_exec rs m f live
  have run : exec rs (chunk m) f =
      if t.stopped then t else t.write (offset m) (next (f.env (offset m))) := by
    simp only [chunk,exec_seq,← show t = exec rs (load m) f from rfl,stops,
      exec_step,Act.apply,Expr.eval,Expr.run,Bin.eval,pos]
    rfl
  dsimp only
  rw [run]
  unfold t at *
  by_cases fail : m ≠ .process ∧ bad rs (f.env (offset m)) = true
  · simp [Validation.step,fail,Holds,stopped,pos,constant,
      valid,out,cursor]
  · have no : (decide (m ≠ .process) && bad rs (f.env (offset m))) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact fail ⟨of_decide_eq_true a,b⟩
    rw [no] at stopped valid out
    simp [Validation.step,fail,Holds,stopped,constant,valid,out,cursor,lvl,
      Frame.env_write,fresh,keep,sink_write,cursors_write,stopped_write]

def view (f : Frame) := (f.env "valid" != 0, f.sink.data)

def rounds (rs : Readers) := (readAt rs 0).length / 3

theorem scan_exec (rs : Readers) (m : Mode) (f : Frame) (live : f.stopped = false) :
    let t := exec rs (scan m) f
    view t = Validation.pass next (bad rs) (update rs (f.env "level")) m (rounds rs) 0 (view f) ∧
      t.env "level" = f.env "level" ∧ t.stopped = false := by
  let start := f.write (offset m) 0
  let init : Validation.State Word (List Word) := ⟨0,(view f).1,(view f).2⟩
  have yes : Holds m (f.env "level") start.env start.sink init := by
    have fresh : "level" ≠ offset m := by cases m <;> decide
    have keep : "valid" ≠ offset m := by cases m <;> decide
    simp [Holds,start,init,view,Frame.env_write,sink_write,fresh,keep]
  have loop : exec rs (scan m) f = exec rs (.scan (.times (rounds rs)) (chunk m)) start := by
    change exec rs (.seq (.step (.assign (offset m) (.lit 0)))
      (.scan (.rows 0 3) (chunk m))) f = _
    rw [exec_seq]
    exact congrArg Prod.fst (rows_eq_times rs 0 3 (chunk m) start 0)
  obtain ⟨inv,_,done⟩ := times (repeats rs m (f.env "level")) (rounds rs) start live yes
  rw [loop]
  exact ⟨Prod.ext inv.2.2.1 inv.2.2.2,inv.2.1,done⟩

end Lorenz.Library.Booking.Visit
