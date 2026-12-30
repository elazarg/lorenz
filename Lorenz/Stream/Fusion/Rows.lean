import Lorenz.Stream.Fusion.Words
import Lorenz.Stream.Rows

/-!
# Record scans with arbitrary offsets

Both passes probe each field using a word address. A missing field
ends the probes for that row, keeping the private bindings already
made and skipping the body. This proof also covers wrapped addresses.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)
namespace Rule

private def fetch (xs : List Word) (pos : Word) : Nat → Nat → List Word
  | _, 0 => []
  | k, n+1 => match xs[(pos + BitVec.ofNat 32 k).toNat]? with
    | some v => v :: fetch xs pos (k+1) n
    | none => []

private theorem probes (rs : Readers) (i : Nat) (slot : String) (body : Block)
    (k : Nat) (keys : List String) (f : Frame) (privateSlot : slot ∉ keys) :
    let ws := fetch (readAt rs i) (f.env slot) k keys.length
    let t := loadFields f keys ws
    exec rs (Rows.bind i slot body k keys) f =
      if ws.length = keys.length then exec rs body t else t := by
  induction keys generalizing k f with
  | nil => simp [Rows.bind,fetch,loadFields]
  | cons key keys ih =>
    have pos : (if k = 0 then Expr.var slot else
        .bin .add (.var slot) (.lit (BitVec.ofNat 32 k))).eval f.env =
        f.env slot + BitVec.ofNat 32 k := by
      split
      · next h => simp [h,Expr.eval,Expr.run]
      · rfl
    simp only [List.mem_cons,not_or] at privateSlot
    rw [Rows.bind,exec_probe,pos]
    simp only [List.length_cons,fetch]
    cases (readAt rs i)[(f.env slot + BitVec.ofNat 32 k).toNat]? with
    | none => simp [exec_skip,loadFields]
    | some w =>
      have tail := ih (k+1) (f.write key w) privateSlot.2
      rw [Frame.env_write,ite_eq_right privateSlot.1] at tail
      simpa only [loadFields,List.length_cons,Nat.succ.injEq] using tail

variable (r : Rule) (e : Expr) (i : Nat) (slot : String) (m : Mode)

private def advance (d : Nat) (pos : Word) := pos + BitVec.ofNat 32 d

private def record (rs : Readers) (pos : Word) :=
  fetch (readAt rs i) pos 0 r.checked.length

def chunk : Block :=
  let stride := Expr.lit (BitVec.ofNat 32 r.checked.length)
  let move := Block.step (.assign slot (.bin .add (.var slot) stride))
  .seq (Rows.bind i slot (r.body e m) 0 (r.keys m)) move

def rows (left right : String) : Block :=
  let pos := if m = .check then left else right
  .seq (.step (.assign pos (.lit 0)))
    (.scan (.rows i r.checked.length) (r.chunk e i pos m))

variable {r e}

private theorem Evidence.bind (proof : r.Evidence e) (rs : Readers) (f : Frame)
    (ok : slot ∈ r.offsets) :
    exec rs (Rows.bind i slot (r.body e m) 0 (r.keys m)) f =
      r.visit e m rs f (r.record i rs (f.env slot)) := by
  have outside := (proof.offsets slot ok).1
  simp only [List.mem_append,not_or] at outside
  have privateSlot : slot ∉ r.keys m := by
    unfold keys
    split
    · exact outside.1
    · exact outside.2
  have len : (r.keys m).length = r.checked.length := by
    unfold keys
    split
    · rfl
    · exact proof.width.symm
  rw [probes rs _ _ _ _ _ _ privateSlot,len]
  rfl

private def Positioned (r : Rule) (start : Frame) (env : Env) (s : Sink)
    (a : Validation.State Word Frame) : Prop :=
  env slot = a.pos ∧ r.Tracks start a.valid a.value env s

private theorem Evidence.fresh (proof : r.Evidence e) (ok : slot ∈ r.offsets) :
    slot ∈ r.hidden ∧ slot ≠ r.valid := by
  refine ⟨by simp [hidden,ok],?_⟩
  exact fun eq => proof.distinct (by simp [← eq,ok])

private theorem Evidence.repeats (proof : r.Evidence e) (rs : Readers)
    (start : Frame) (ok : slot ∈ r.offsets) :
    Repeats rs (r.chunk e i slot m) (Positioned slot r start)
      (r.tick rs start m (advance r.checked.length) (r.record i rs)) := by
  rintro f a live ⟨pos,pre⟩
  let step := r.tick rs start m (advance r.checked.length) (r.record i rs) a
  let ws := r.record i rs a.pos
  let t := r.visit e m rs f ws
  have stay : t.env slot = a.pos := (proof.offset m rs f live ok ws).trans pos
  have place : step.1.pos = if step.2 then a.pos else advance r.checked.length a.pos := by
    simp only [step,tick,Validation.step]
    split <;> rfl
  obtain ⟨next,cursor,stop⟩ :=
    proof.transfer rs m (advance r.checked.length) (r.record i rs) a pre live
  have stopped : t.stopped = step.2 := stop
  let bind := Rows.bind i slot (r.body e m) 0 (r.keys m)
  have load : exec rs bind f = t := by rw [proof.bind i slot m rs f ok,pos]
  have exits : (bind.exits && t.stopped) = step.2 := by
    rw [← stopped]
    cases stop : t.stopped with
    | false => exact Bool.and_false _
    | true => rw [bind.exits_of_stopped rs f 0 live ((congrArg Frame.stopped load).trans stop)]; rfl
  have first : exec rs (r.chunk e i slot m) f =
      if step.2 then t else t.write slot (advance r.checked.length a.pos) := by
    unfold bind at *
    simp only [chunk,exec_seq,load,exits,exec_step,Act.apply,Expr.eval,Expr.run,Bin.eval,stay]
    rfl
  dsimp only
  rw [first]
  obtain ⟨hidden,other⟩ := proof.fresh slot ok
  cases halt : step.2 with
  | true =>
    rw [halt] at place
    exact ⟨⟨stay.trans place.symm,next⟩,cursor,stopped.trans halt⟩
  | false =>
    rw [halt] at place
    refine ⟨⟨?_,next.ignore hidden other _⟩,cursor,stopped.trans halt⟩
    simp only [Bool.false_eq_true,ite_false,Frame.env_write,ite_true]
    exact place.symm

theorem Evidence.rows (proof : r.Evidence e) (rs : Readers) (x y : String)
    (left : x ∈ r.offsets) (right : y ∈ r.offsets) :
    r.Runs rs (fun m => r.rows e i m x y) (advance r.checked.length)
      (r.record i rs) ((readAt rs i).length / r.checked.length) 0 := by
  intro m start f v acc live tracked
  let pos := if m = .check then x else y
  have ok : pos ∈ r.offsets := by unfold pos; split <;> assumption
  obtain ⟨hidden,other⟩ := proof.fresh pos ok
  let init := f.write pos 0
  let n := (readAt rs i).length / r.checked.length
  have sync : Positioned pos r start init.env init.sink ⟨0,v,acc⟩ :=
    ⟨by simp [init,Frame.env_write],tracked.ignore hidden other 0⟩
  have schedule : exec rs (r.rows e i m x y) f =
      exec rs (.scan (.times n) (r.chunk e i pos m)) init := by
    unfold Rule.rows
    dsimp only
    rw [exec_seq]
    exact congrArg Prod.fst (rows_eq_times rs i r.checked.length (r.chunk e i pos m) init 0)
  have out := times (proof.repeats i pos m rs start ok) n init live sync
  rw [schedule]
  exact ⟨out.1.2,out.2.2⟩

end Rule
end Lorenz.Stream.Fusion
