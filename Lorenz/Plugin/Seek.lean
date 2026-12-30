import Lorenz.Plugin.Code
import Lorenz.Loan.Range

/-! A partition search over one immutable plugin reader. The lower bound
and upper bound are word locals. Their difference fits even when their
sum does not. The two other locals hold the midpoint and its value. -/
namespace Lorenz.Plugin.Seek
open Wasm (Word Expr)
open Loan (Window)

private def midpoint (base : Nat) : Expr :=
  .bin .add (.get base) (.bin .shr (.bin .sub (.get (base+1)) (.get base)) (.const 1))

private def visit (reader base : Nat) (pred : Expr) : Code :=
  .branch (.bin .eq (.get base) (.get (base+1))) .stop
    (.seq (.set (base+2) (midpoint base))
      (.probe reader (base+3) (.get (base+2))
        (.branch pred (.set base (.bin .add (.get (base+2)) (.const 1)))
          (.set (base+1) (.get (base+2)))) .stop))

/-- Return the partition point in local `base`. The predicate reads the
candidate word in `base+3` and may use captured locals below `base`.
The reader capacity bounds the loop. Its actual length initializes the
window before writing any local, even if the length slot is reused. -/
def code (reader base : Nat) (pred : Wasm.Expr) (capacity : Nat) : Code :=
  .seq (.set (base+1) (.get (lenSlot reader)))
    (.seq (.set base (.const 0)) (.loop (.times (Loan.bits capacity)) (visit reader base pred)))

private structure Saved (s : State) (base : Nat) (t : State) : Prop where
  sink : t.sink = s.sink
  active : t.stopped = false
  kept : ∀ j, j < base → t.env j = s.env j

private structure Ready (s : State) (base : Nat) (t : State) (w : Window) : Prop extends
    Saved s base t where
  lo : (t.env base).toNat = w.lo
  hi : (t.env (base+1)).toNat = w.hi

private theorem Saved.write {s u : State} {base i : Nat} (h : Saved s base u)
    (atLeast : base ≤ i) (x : Word) : Saved s base (u.write i x) := by
  refine ⟨h.sink, h.active, fun j lt => ?_⟩
  simp [Wasm.store, show j ≠ i by omega, h.kept j lt]

private theorem midpoint_ok (a b : Word) (h : a.toNat < b.toNat) :
    (a + ((b-a) >>> (1:Nat))).toNat = (a.toNat + b.toNat) / 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt h)), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  omega

private def Test (rs : Stream.Readers) (s : State) (reader base : Nat) (pred : Expr)
    (accept : Nat → Bool) :=
  ∀ (t : State) (i : Nat), (∀ j, j < base → t.env j = s.env j) →
    i < (Stream.readAt rs reader).length →
    t.env (base+3) = (Stream.readAt rs reader)[i]?.getD 0 →
    ∃ v, pred.eval t.env = some v ∧ (v != 0) = accept i

variable {rs : Stream.Readers} {s u : State} {reader base : Nat} {pred : Expr}
  {accept : Nat → Bool} {w : Window}

private theorem probe (test : Test rs s reader base pred accept)
    (ok : Ready s base u w) (openWindow : w.lo < w.hi)
    (fit : w.hi ≤ (Stream.readAt rs reader).length) :
    ∃ t, (visit reader base pred).eval rs u = some t ∧ Ready s base t (w.step accept) := by
  have lt : (u.env base).toNat < (u.env (base+1)).toNat := by rw [ok.lo,ok.hi]; exact openWindow
  have ne : u.env base ≠ u.env (base+1) := fun eq => Nat.ne_of_lt lt (congrArg BitVec.toNat eq)
  let m := u.env base + ((u.env (base+1) - u.env base) >>> (1:Nat))
  have mid : m.toNat = (w.lo+w.hi)/2 := (midpoint_ok _ _ lt).trans (by rw [ok.lo,ok.hi])
  have below : m.toNat < w.hi := by omega
  have inside := Nat.lt_of_lt_of_le below fit
  let x := (Stream.readAt rs reader)[m.toNat]?.getD 0
  have lookup : (Stream.readAt rs reader)[m.toNat]? = some x := by
    simp [x, List.getElem?_eq_getElem inside]
  let a := u.write (base+2) m
  let t := a.write (base+3) x
  have saved : Saved s base t := (ok.toSaved.write (by omega) m).write (by omega) x
  have read : a.env (base+2) = m := by simp [a,Wasm.store]
  have temp : t.env (base+2) = m := by simp [t,Wasm.store,read]
  obtain ⟨v,ev,decided⟩ := test t m.toNat saved.kept inside (by simp [t,Wasm.store,x])
  have exec : (visit reader base pred).eval rs u =
      some (if v = 0 then t.write (base+1) m else t.write base (m+1)) := by
    have get : (midpoint base).eval u.env = some m := rfl
    have put : u.write (base+2) m = a := rfl
    have item : a.write (base+3) x = t := rfl
    have active : a.stopped = false := ok.active
    simp only [visit, Code.eval, Expr.eval, Wasm.Bin.apply, Wasm.truth, beq_eq_false_iff_ne.mpr ne,
      Bool.false_eq_true, ite_false, ite_true, Option.map_some, bind, Option.bind_some, get,
      put, active, read, lookup, item, ev, temp]
    split <;> rfl
  refine ⟨_,exec,?_⟩
  rw [Window.step,ite_eq_left openWindow,←mid]
  by_cases zero : v = 0
  · have no : accept m.toNat = false := by simp [←decided,zero]
    simp only [zero,no,Bool.false_eq_true,ite_true,ite_false]
    refine ⟨saved.write (by omega) _,?_,?_⟩
    · simp [t,a,Wasm.store,ok.lo]
    · simp [Wasm.store]
  · have yes : accept m.toNat = true := decided.symm.trans (bne_iff_ne.mpr zero)
    simp only [yes,ite_true,ite_eq_right zero]
    refine ⟨saved.write (by omega) _,?_,?_⟩
    · have hi : w.hi < 2^32 := by rw [←ok.hi]; exact (u.env _).isLt
      have small : m.toNat+1 < 2^32 := Nat.lt_of_le_of_lt below hi
      simp [Wasm.store, BitVec.toNat_add, Nat.mod_eq_of_lt small]
    · simp [t,a,Wasm.store,ok.hi]

private theorem closed (accept : Nat → Bool) (k : Nat) (same : w.lo = w.hi) :
    w.seek accept k = w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have idle : w.step accept = w := by simp [Window.step,same]
    rw [Window.seek,idle,ih]

/-- Once the loan's remaining probes reach zero, the window is closed.
Additional target iterations cannot change the answer. -/
private theorem loop (test : Test rs s reader base pred accept)
    (bound fuel k : Nat) (enough : k ≤ fuel) (ok : Ready s base u w)
    (order : w.lo ≤ w.hi) (fit : w.hi ≤ (Stream.readAt rs reader).length)
    (width : w.hi - w.lo < 2^k) :
    ∃ t, visits (.times bound) ((visit reader base pred).eval rs) fuel ([],[]) u = some t ∧
      Ready s base t (w.seek accept k) := by
  induction fuel generalizing k u w with
  | zero =>
    have small : k = 0 := by omega
    subst k
    exact ⟨u,rfl,ok⟩
  | succ fuel ih =>
    by_cases lt : w.lo < w.hi
    · cases k with
      | zero => rw [Nat.pow_zero] at width; omega
      | succ k =>
        obtain ⟨v,e,next⟩ := probe test ok lt fit
        have shrink : (w.step accept).lo ≤ (w.step accept).hi ∧
            (w.step accept).hi ≤ (Stream.readAt rs reader).length ∧
            (w.step accept).hi - (w.step accept).lo < 2^k := by
          rw [Nat.pow_succ] at width
          rw [Window.step,ite_eq_left lt]
          dsimp only
          split <;> dsimp only <;> omega
        simp only [visits,Traversal.advance,bind,Option.bind_some,e,next.active,
          Bool.false_eq_true,ite_false,Window.seek]
        exact ih k (Nat.le_of_succ_le_succ enough) next shrink.1 shrink.2.1 shrink.2.2
    · have eq : w.lo = w.hi := by omega
      have same : u.env base = u.env (base+1) :=
        BitVec.eq_of_toNat_eq (by rw [ok.lo,ok.hi,eq])
      have halt : (visit reader base pred).eval rs u = some {u with stopped := true} := by
        simp [visit,Code.eval,Expr.eval,Wasm.Bin.apply,Wasm.truth,same]
      rw [closed accept k eq]
      refine ⟨u,?_,ok⟩
      simp [visits,Traversal.advance,halt,←ok.active]

/-- Agreement with the loan machine does not require sortedness. A prefix
condition is needed only when interpreting the answer as a rank. -/
theorem correct {reader base capacity : Nat} {pred : Wasm.Expr} (rs : Stream.Readers) (s : State)
    (accept : Nat → Bool) (run : s.stopped = false)
    (hlen : (s.env (lenSlot reader)).toNat = (Stream.readAt rs reader).length)
    (short : (Stream.readAt rs reader).length ≤ capacity)
    (test : ∀ (t : State) (i : Nat), (∀ j, j < base → t.env j = s.env j) →
      i < (Stream.readAt rs reader).length →
      t.env (base+3) = (Stream.readAt rs reader)[i]?.getD 0 →
      ∃ v, pred.eval t.env = some v ∧ (v != 0) = accept i) :
    ∃ t, (code reader base pred capacity).eval rs s = some t ∧ t.sink = s.sink ∧ t.stopped = false ∧
      (∀ j, j < base → t.env j = s.env j) ∧
      t.env base = BitVec.ofNat 32 (min (Loan.Window.seek accept
        (Loan.bits (Stream.readAt rs reader).length) ⟨0,(Stream.readAt rs reader).length⟩).lo
        (2^32-1)) := by
  let n := (Stream.readAt rs reader).length
  have width : n < 2^(Loan.bits n) := by
    by_cases zero : n = 0
    · simp [Loan.bits,zero]
    simpa [Loan.bits,zero] using Nat.lt_log2_self (n := n)
  let a := s.write (base+1) (s.env (lenSlot reader))
  let u := a.write base 0
  have init : Saved s base s := ⟨rfl,run,fun _ _ => rfl⟩
  have start : Ready s base u ⟨0,n⟩ := by
    refine ⟨(init.write (by omega) _).write (by omega) _,?_,?_⟩
    · simp [u,Wasm.store]
    · simp [u,a,Wasm.store,hlen,n]
  obtain ⟨t,ev,res⟩ := loop (reader := reader) (pred := pred) test (Loan.bits capacity) _ _
    (Loan.bits_mono short) start (Nat.zero_le _) (Nat.le_refl _) (by simpa using width)
  refine ⟨t,?_,res.sink,res.active,res.kept,?_⟩
  · have active : a.stopped = false := run
    have high : s.write (base+1) (s.env (lenSlot reader)) = a := rfl
    have low : a.write base 0 = u := rfl
    simp only [code,Code.eval,Expr.eval,Option.map_some,Option.bind_some,high,active,low,
      start.active,Bool.false_eq_true,ite_false]
    exact ev
  · rw [←res.lo,Nat.min_eq_left (Nat.le_sub_one_of_lt (t.env base).isLt)]
    simp

end Lorenz.Plugin.Seek
