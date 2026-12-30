import Lorenz.Stream.Rows
import Lorenz.Stream.Repeat
import Lorenz.Stream.Preserve

/-!
# Folding a stream of fixed-width records

Give each record a list of fields in declaration order. A visit receives
these words and optionally its zero-based ordinal. The proof sees the body
after the probes and keeps the result of a visit that breaks.
-/
namespace Lorenz.Stream.Fold
open Scalar

variable {α β : Type}

/-- Bind the field names and then the optional ordinal, in source order. -/
def bindRow (ordinal : Option String) (j : Nat) : Frame → List String → List Word → Frame
  | f, key :: keys, x :: xs => bindRow ordinal j (f.write key x) keys xs
  | f, _, _ => match ordinal with
    | none => f
    | some key => f.write key (BitVec.ofNat 32 j)

def foldRows (step : α → Nat → β → α × Bool) : Nat → α → List β → α
  | _, a, [] => a
  | j, a, x :: xs =>
    let r := step a j x
    if r.2 then r.1 else foldRows step (j+1) r.1 xs

def ImplementsRows (rs : Readers) (keys : List String) (ordinal : Option String) (body : Block)
    (fields : β → List Word) (inv : Env → Sink → α → Prop)
    (step : α → Nat → β → α × Bool) : Prop :=
  ∀ (f : Frame) a j x, j < 2^32 → f.stopped = false → inv f.env f.sink a →
    let out := exec rs body (bindRow ordinal j f keys (fields x))
    inv out.env out.sink (step a j x).1 ∧ out.cursors = f.cursors ∧ out.stopped = (step a j x).2

private def withOrdinal (pos : String) (d : Nat) (ordinal : Option String) (body : Block) : Block :=
  match ordinal with
  | none => body
  | some key =>
    .seq (.step (.assign key (.bin .div (.var pos) (.lit (BitVec.ofNat 32 d))))) body

/-- Check the actual probes, optional ordinal and body for writes to the
private position, including writes inside nested scans. -/
def rowSafe (depth i : Nat) (keys : List String) (ordinal : Option String) (body : Block) : Bool :=
  let pos := "$row" ++ toString depth
  (Rows.bind i pos (withOrdinal pos keys.length ordinal body) 0 keys).preserves pos

variable {rs : Readers} {keys : List String} {ordinal : Option String} {body : Block}

private theorem bind_exec {i d j k : Nat} {pos : String} {f : Frame}
    (fit : (readAt rs i).length < 2^32) (positive : 0 < d)
    (inside : j < (readAt rs i).length / d)
    (safe : (Rows.bind i pos (withOrdinal pos d ordinal body) k keys).preserves pos = true)
    (offset : f.env pos = BitVec.ofNat 32 (j*d)) (width : k + keys.length = d) :
    exec rs (Rows.bind i pos (withOrdinal pos d ordinal body) k keys) f =
      exec rs body (bindRow ordinal j f keys (((readAt rs i).drop (j*d+k)).take keys.length)) := by
  induction keys generalizing k f with
  | nil =>
    have small := Nat.lt_trans (rowIndex_lt inside positive) fit
    have cap : d ≤ (readAt rs i).length := by
      simpa using (Nat.le_div_iff_mul_le positive).mp (Nat.zero_lt_of_lt inside)
    have idx := Nat.lt_of_lt_of_le inside (Nat.div_le_self ..)
    have div : (BitVec.ofNat 32 (j*d) / BitVec.ofNat 32 d) = BitVec.ofNat 32 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j*d < 2^32 by omega),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap fit), Nat.mul_div_cancel j positive,
        Nat.mod_eq_of_lt (Nat.lt_trans idx fit)]
    cases ordinal <;> simp [Rows.bind, withOrdinal, bindRow, exec_seq, exec_step, Block.exits,
      Act.apply, Expr.eval, Expr.run, Bin.eval, offset, div]
  | cons key keys ih =>
    change (decide (pos ≠ key) && (_ && _)) = true at safe
    obtain ⟨fresh, rest⟩ := Bool.and_eq_true_iff.mp safe
    have valid := rowIndex_lt inside (show k < d by simp at width; omega)
    have small := Nat.lt_trans valid fit
    have index : ((if k = 0 then Expr.var pos
        else .bin .add (.var pos) (.lit (BitVec.ofNat 32 k))).eval f.env).toNat = j*d+k := by
      split
      · subst k
        simpa [Expr.eval, Expr.run, offset] using Nat.mod_eq_of_lt small
      · simp [Expr.eval, Expr.run, Bin.eval, offset, BitVec.ofNat_add_ofNat, Nat.mod_eq_of_lt small]
    rw [Rows.bind, exec_probe, index, List.getElem?_eq_getElem valid]
    simp only [List.length_cons, List.drop_eq_getElem_cons valid, List.take_succ_cons, bindRow]
    exact ih (Bool.and_eq_true_iff.mp rest).1
      (by rw [Frame.env_write, ite_eq_right (of_decide_eq_true fresh), offset])
      (by simp at width; omega)

variable {fields : β → List Word} {inv : Env → Sink → α → Prop}
    {step : α → Nat → β → α × Bool}

/-- A flat reader encoding complete records runs the same fold as the list
of records. The invariant must ignore the scan's own offset, but may keep
any enclosing offsets or fields. A break ends only this scan. -/
theorem scannedRows (h : ImplementsRows rs keys ordinal body fields inv step)
    (depth i : Nat) (xs : List β)
    (packed : readAt rs i = xs.flatMap fields) (fit : (readAt rs i).length < 2^32)
    (positive : 0 < keys.length) (width : ∀ x, (fields x).length = keys.length)
    (safe : rowSafe depth i keys ordinal body = true)
    (hide : ∀ (s : Frame) x v, inv s.env s.sink v →
      inv (s.write ("$row" ++ toString depth) x).env s.sink v)
    (f : Frame) {a : α} (live : f.stopped = false) (init : inv f.env f.sink a) :
    let out := exec rs (Rows.scan depth i keys ordinal body) f
    inv out.env out.sink (foldRows step 0 a xs) ∧ out.cursors = f.cursors ∧ out.stopped = false := by
  let pos := "$row" ++ toString depth
  let d := keys.length
  let n := (readAt rs i).length / d
  let visit := Rows.bind i pos (withOrdinal pos d ordinal body) 0 keys
  let move := Block.step (.assign pos (.bin .add (.var pos) (.lit (BitVec.ofNat 32 d))))
  let chunk := visit.seq move
  let code : Code := .seq (.prim (.step (.advance (.times n)))) (chunk.code rs)
  let loop := (guardRunning chunk.exits code).run sem
  have count : n = xs.length := by
    simp [n, d, packed, List.length_flatMap, width, List.map_const', List.sum_replicate_nat,
      Nat.mul_div_cancel _ positive]
  have go (ys : List β) (j : Nat) (s : Frame) (u : Nat) (v : α)
      (left : j + ys.length = n) (reader : (readAt rs i).drop (j*d) = ys.flatMap fields)
      (offset : s.env pos = BitVec.ofNat 32 (j*d)) (active : s.stopped = false)
      (ok : inv s.env s.sink v) :
      let t := (Prog.iter loop ys.length s u).1
      inv t.env t.sink (foldRows step j v ys) ∧ t.cursors = s.cursors := by
    induction ys generalizing j s u v with
    | nil => exact ⟨ok, rfl⟩
    | cons x ys ih =>
      simp only [List.length_cons] at left
      have inside : j < n := by omega
      have small := Nat.lt_trans (Nat.lt_of_lt_of_le inside (Nat.div_le_self ..)) fit
      let t := exec rs visit s
      have applied : t = exec rs body (bindRow ordinal j s keys (fields x)) := by
        have binding := bind_exec (keys := keys) (ordinal := ordinal) (body := body) (k := 0)
          fit positive inside safe offset (Nat.zero_add _)
        rw [Nat.add_zero, reader, List.flatMap_cons, ← width x, List.take_left, width x] at binding
        exact binding
      have one : inv t.env t.sink (step v j x).1 ∧ t.cursors = s.cursors ∧
          t.stopped = (step v j x).2 := by
        rw [applied]
        exact h s v j x small active ok
      have gate : (visit.exits && t.stopped) = (step v j x).2 := by
        rw [← one.2.2]
        cases halt : t.stopped with
        | false => exact Bool.and_false _
        | true => rw [visit.exits_of_stopped rs s 0 active halt]; rfl
      have advance : (Scan.times n).advance s = s := by unfold Scan.advance; split <;> rfl
      have first : (loop s u).1 = exec rs chunk s := by
        simp only [loop, guardRunning_run, active, Bool.and_false, Bool.false_eq_true, ite_false,
          code, Prog.run, Prog.thenRun, sem, Act.apply, advance, exec_eq]
      have loc : t.env pos = BitVec.ofNat 32 (j*d) := (visit.env_eq pos rs s safe).trans offset
      have next : (loop s u).1 = if (step v j x).2 then t
          else t.write pos (BitVec.ofNat 32 ((j+1)*d)) := by
        rw [first, exec_seq]
        simp only [← show t = exec rs visit s from rfl, gate, move, exec_step, Act.apply,
          Expr.eval, Expr.run, Bin.eval, loc, BitVec.ofNat_add_ofNat, Nat.succ_mul]
      simp only [List.length_cons, Prog.iter, Prog.thenRun, foldRows, next]
      cases quit : (step v j x).2 with
      | false =>
        have tail : (readAt rs i).drop ((j+1)*d) = ys.flatMap fields := by
          rw [Nat.succ_mul, ← List.drop_drop, reader, List.flatMap_cons, show d = _ from (width x).symm,
            List.drop_left]
        exact (ih (j+1) (t.write pos (BitVec.ofNat 32 ((j+1)*d))) _ _ (by omega) tail
          (by simp [Frame.env_write])
          (one.2.2.trans quit) (hide t _ _ one.1)).imp_right (·.trans one.2.1)
      | true =>
        have halt := one.2.2.trans quit
        have exits : chunk.exits = true := by
          have cut := gate.trans quit
          exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mp cut).1)
        simp only [ite_true, show Prog.iter loop ys.length t _ = _ from
          iter_stopped exits halt code _ _]
        exact ⟨one.1, one.2.1⟩
  let start := f.write pos 0
  have result := go xs 0 {start with cursors := ([],[]) :: start.cursors}
    ((Usage.tick 1).cells.remaining 0) a (by simp [count]) (by simp [packed])
    (by simp [start, env_mk, Frame.env_write]) live (hide _ _ _ init)
  have schedule : exec rs (Rows.scan depth i keys ordinal body) f =
      exec rs (.scan (.times n) chunk) start := by
    change exec rs (.seq (.step (.assign pos (.lit 0))) (.scan (.rows i d) chunk)) f = _
    rw [exec_seq]
    exact congrArg Prod.fst (rows_eq_times rs i d chunk start 0)
  rw [schedule]
  simp only [← count] at result
  exact ⟨result.1, congrArg List.tail result.2, rfl⟩

end Lorenz.Stream.Fold
