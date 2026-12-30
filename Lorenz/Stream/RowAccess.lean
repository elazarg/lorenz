import Lorenz.Stream.Until

/-! Checked word addressing for one named field. The private register is
used only within one statement, before either user continuation runs. -/
namespace Lorenz.Stream
open Scalar Fold

/-- Writing a pending word back to the same position preserves the
entire sink, including its committed prefix and high-water mark. -/
theorem Sink.put_pending {s : Sink} {i : Nat} {w : Word}
    (found : s.pending? i = some w) : s.put i w = s := by
  obtain ⟨lo,hi,atWord⟩ := (s.pending?_eq_some_iff i w).mp found
  simp only [Sink.data,List.reverse_reverse,Array.getElem?_toList] at atWord
  obtain ⟨h,rfl⟩ := Array.getElem?_eq_some_iff.mp atWord
  simp [Sink.put,lo,hi,Array.set_getElem_self]

namespace RowAccess

/-- Word number in delivery order, computed without wrapping. -/
def position (d k : Nat) (e : Expr) (f : Frame) : Nat :=
  (e.eval f.env).toNat * d + k

/-- A word bound on the ordinal suffices for both arithmetic operations.
This uses no facts about the capacity chosen by the client. -/
def direct (d k : Nat) (e : Expr) : Bool := decide (e.upper * d + k < 2^32)

def staged (d k : Nat) (e : Expr) (f : Frame) : Frame :=
  match e with
  | .lit _ => f
  | _ => if direct d k e then f else f.write "$ordinal" (e.eval f.env)

@[simp] theorem staged_sink (d k : Nat) (e : Expr) (f : Frame) : (staged d k e f).sink = f.sink := by
  unfold staged; split
  · rfl
  · split <;> rfl

theorem staged_env (d k : Nat) (e : Expr) (f : Frame) {x : String} (h : x ≠ "$ordinal") :
    (staged d k e f).env x = f.env x := by
  unfold staged; split
  · rfl
  · split <;> simp [Frame.env_write,h]

private def word (n : Nat) : Expr := .lit (BitVec.ofNat 32 n)

/-- Rounding a word offset down to a power-of-two record boundary
clears the low bits, even when the original offset is odd. -/
private def scale (d : Nat) (e : Expr) : Expr :=
  match e with
  | .bin .shr x (.lit n) =>
    if n.toNat ≥ 32 then .bin .mul e (word d)
    else if BitVec.ofNat 32 d = BitVec.twoPow 32 n.toNat then
      .bin .band x (.lit (BitVec.allOnes 32 <<< n.toNat))
    else .bin .mul e (word d)
  | _ => .bin .mul e (word d)

private theorem scale_eval (d : Nat) (e : Expr) (env : Env) :
    (scale d e).eval env = (e.eval env) * BitVec.ofNat 32 d := by
  unfold scale
  split
  · split
    · rfl
    · rename_i small
      split
      · rename_i eq
        simp only [Expr.eval, Expr.run, Bin.eval, Nat.lt_of_not_ge small, ite_true, eq,
          BitVec.mul_twoPow_eq_shiftLeft, BitVec.shiftLeft_ushiftRight]
      · rfl
  · rfl

/-- Constant ordinals fold directly to a literal word offset. -/
def address (d k : Nat) (e : Expr) : Expr :=
  match e with
  | .lit i => word (i.toNat * d + k)
  | _ => .bin .add (scale d (if direct d k e then e else .var "$ordinal")) (word k)

/-- Guard the multiplication *and* addition before running the access.
There is no sentinel address, even for a source array longer than 2^32. -/
private def checked (d k : Nat) (e : Expr) (yes no : Block) : Block :=
  match e with
  | .lit i => if i.toNat * d + k < 2^32 then yes else no
  | _ => if direct d k e then yes else .seq (.step (.assign "$ordinal" e))
      (.branch (.cond (.bin .le (.var "$ordinal") (word ((2^32 - 1 - k) / d)))) yes no)

def update (d k : Nat) (e : Expr) (old : String) (v : Expr) (hit : String) : Block :=
  checked d k e (.step (.update (address d k e) old v hit)) (.step (.assign hit (.lit 0)))

/-- An overflow and an out-of-range address take the same else arm.
Share it so nested probes cannot duplicate a user block exponentially. -/
def share (d k : Nat) (e : Expr) (no : Block) : Bool :=
  match e, no with
  | .lit _, _ | _, .skip => false
  | _, _ => !direct d k e

private def flagBlock (b : Word) : Block := .step (.assign "$ordinal" (.lit b))

def probe (d k reader : Nat) (e : Expr) (x : String) (yes no : Block) : Block :=
  let g := Test.probe reader (address d k e) x
  if share d k e no then
    .seq (checked d k e (.branch g (flagBlock 1) (flagBlock 0)) (flagBlock 0))
      (.branch (.cond (.var "$ordinal")) yes no)
  else checked d k e (.branch g yes no) no

-- A constant overflow removes the update and its binding of x. Drop
-- the unreachable arm too, so its variable needs no target slot.
private def onHit (d k : Nat) (e : Expr) (yes : Block) : Block :=
  match e with
  | .lit i => if i.toNat * d + k < 2^32 then yes else .skip
  | _ => yes

/-- Expose the old word in the success arm of a pending read. A plain
word array has stride one and field zero. -/
def pending (d k : Nat) (e : Expr) (x : String) (yes no : Block) : Block :=
  .seq (update d k e x (.var x) "$found")
    (.branch (.cond (.var "$found")) (onHit d k e yes) no)

variable {d k : Nat} (field : k < d) (fits : d < 2^32)
include field fits

theorem address_ok (e : Expr) (f : Frame) (safe : position d k e f < 2^32) :
    ((address d k e).eval (staged d k e f).env).toNat = position d k e f := by
  unfold address staged
  split
  · simp only [word, Expr.eval, Expr.run, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt safe
  · have mul : (e.eval f.env).toNat * d < 2^32 := by unfold position at safe; omega
    change ((scale d (if direct d k e then e else .var "$ordinal")).eval _ +
      BitVec.ofNat 32 k).toNat = _
    rw [scale_eval]
    split <;> simp only [Expr.eval, Expr.run, Frame.env_write, ite_true,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.mod_eq_of_lt (Nat.lt_trans field fits)]
    all_goals
      change ((e.eval f.env).toNat * d % 2^32 + k) % 2^32 = _
      rw [Nat.mod_eq_of_lt mul]
      exact Nat.mod_eq_of_lt safe

private theorem checked_exec (rs : Readers) (e : Expr) (yes no : Block) (f : Frame) :
    exec rs (checked d k e yes no) f =
      if position d k e f < 2^32 then exec rs yes (staged d k e f) else exec rs no (staged d k e f) := by
  unfold checked staged
  split
  · simp only [position,Expr.eval,Expr.run]
    split <;> rename_i h <;> simp only [h,ite_true,ite_false]
  · split
    · rename_i h
      have safe : position d k e f < 2^32 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right d (e.bounded f.env)) k)
          (of_decide_eq_true h)
      rw [ite_eq_left safe]
    have guard (w : Word) :
        (Bin.le.eval w (BitVec.ofNat 32 ((2^32 - 1 - k) / d)) != 0) =
          decide (w.toNat * d + k < 2^32) := by
      have bound := Nat.div_le_self (2^32 - 1 - k) d
      have h : (2^32 - 1 - k) / d < 2^32 := by omega
      have iff : w ≤ BitVec.ofNat 32 ((2^32 - 1 - k) / d) ↔ w.toNat * d + k < 2^32 := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
          Nat.le_div_iff_mul_le (show 0 < d by omega)]
        omega
      by_cases b : w.toNat * d + k < 2^32 <;> simp [Bin.eval,flag,iff,b]
    simp only [exec_seq,Block.exits,Bool.false_and,Bool.false_eq_true,ite_false,
      exec_step,Act.apply,exec_if,Expr.eval,Expr.run,word,Frame.env_write,ite_true,guard,
      decide_eq_true_eq,position]
    rfl

theorem update_exec (rs : Readers) (e : Expr) (old : String) (v : Expr) (hit : String)
    (f : Frame) :
    let j := position d k e f
    let s := staged d k e f
    exec rs (update d k e old v hit) f =
      match if j < 2^32 then f.sink.pending? j else none with
      | none => s.write hit 0
      | some w =>
        let t := s.write old w
        {t with sink := f.sink.put j (v.eval t.env)}.write hit 1 := by
  simp only [update, checked_exec field fits, exec_step, Act.apply, staged_sink]
  split
  · rename_i h
    rw [address_ok field fits e f h]
    cases f.sink.pending? (position d k e f) <;> rfl
  · rfl

/-- A successful update replaces just the requested word in delivery
order and preserves the committed prefix. -/
theorem update_hit (rs : Readers) (e : Expr) (old : String) (v : Expr) (hit : String)
    (f : Frame) (w : Word) (safe : position d k e f < 2^32)
    (found : f.sink.pending? (position d k e f) = some w) :
    let t := exec rs (update d k e old v hit) f
    t.env hit = 1 ∧ t.sink.committed = f.sink.committed ∧
    t.sink.data.reverse = f.sink.data.reverse.set (position d k e f)
      (v.eval ((staged d k e f).write old w).env) := by
  obtain ⟨lo,hi,_⟩ := (Sink.pending?_eq_some_iff ..).mp found
  simp only [update_exec field fits, safe, ite_true, found, Frame.env_write, sink_write,
    Sink.put_committed, Sink.put_data _ _ _ lo hi, and_self]

theorem update_miss (rs : Readers) (e : Expr) (old : String) (v : Expr) (hit : String)
    (f : Frame) (miss : ¬ (position d k e f < 2^32 ∧
      f.sink.mark ≤ position d k e f ∧ position d k e f < f.sink.size)) :
    exec rs (update d k e old v hit) f = (staged d k e f).write hit 0 := by
  rw [update_exec field fits]
  dsimp only
  by_cases h : position d k e f < 2^32
  · rw [ite_eq_left h, (Sink.pending?_eq_none_iff ..).mpr (fun p => miss ⟨h,p⟩)]
  · rw [ite_eq_right h]

theorem probe_exec (rs : Readers) (reader : Nat) (e : Expr) (x : String)
    (yes no : Block) (f : Frame) :
    let j := position d k e f
    let s := staged d k e f
    let mark := fun (t : Frame) (b : Word) => if share d k e no then t.write "$ordinal" b else t
    exec rs (probe d k reader e x yes no) f =
      match if j < 2^32 then (readAt rs reader)[j]? else none with
      | some w => exec rs yes (mark (s.write x w) 1)
      | none => exec rs no (mark s 0) := by
  unfold probe
  dsimp only
  split
  · have stop (g : Test) :
        (checked d k e (.branch g (flagBlock 1) (flagBlock 0)) (flagBlock 0)).exits = false := by
      unfold checked
      split
      · split <;> rfl
      · split <;> rfl
    simp only [exec_seq,stop,Bool.false_and,Bool.false_eq_true,ite_false,checked_exec field fits]
    split
    · rename_i h
      rw [exec_probe,address_ok field fits e f h]
      cases (readAt rs reader)[position d k e f]? <;>
        simp [flagBlock,exec_step,Act.apply,exec_if,Expr.eval,Expr.run,Frame.env_write]
    · simp [flagBlock,exec_step,Act.apply,exec_if,Expr.eval,Expr.run,Frame.env_write]
  · simp only [checked_exec field fits]
    split
    · rename_i h
      rw [exec_probe,address_ok field fits e f h]
      cases (readAt rs reader)[position d k e f]? <;> rfl
    · rfl

/-- A miss includes overflow, the committed prefix, and the uninitialized
suffix. In both cases the continuation sees the original sink. -/
theorem pending_exec (rs : Readers) (e : Expr) (x : String)
    (yes no : Block) (f : Frame) :
    let j := position d k e f
    let s := staged d k e f
    exec rs (pending d k e x yes no) f =
      match if j < 2^32 then f.sink.pending? j else none with
      | some w => exec rs yes ((s.write x w).write "$found" 1)
      | none => exec rs no (s.write "$found" 0) := by
  have stop : (update d k e x (.var x) "$found").exits = false := by
    unfold update checked
    split <;> split <;> rfl
  simp only [pending,exec_seq,stop,Bool.false_and,Bool.false_eq_true,ite_false,
    update_exec field fits]
  by_cases h : position d k e f < 2^32
  · rw [ite_eq_left h]
    cases found : f.sink.pending? (position d k e f) with
    | none => simp [exec_if,Expr.eval,Expr.run,Frame.env_write]
    | some w =>
      have same := (Sink.put_pending found).trans (staged_sink d k e f).symm
      have arm : onHit d k e yes = yes := by
        cases e <;> first | rfl | exact ite_eq_left h
      simp [arm,exec_if,Expr.eval,Expr.run,Frame.env_write,same,-staged_sink]
      rfl
  · simp [h,exec_if,Expr.eval,Expr.run,Frame.env_write]

end RowAccess
end Lorenz.Stream
