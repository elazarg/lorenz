import Proofs.Varint
import Lorenz.Stream.Repeat

/-!
# Round trips with the parsed encoder

Four visits suffice for the continuing groups of any unsigned word.
The final emit writes the remaining quotient without a continuation bit.
-/
namespace Lorenz.Library.Varint.Encoder
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def source : Named.Source :=
  ⟨"varint.lor", [
    ("../../lib/varint.lorlib", include_str "../lib/varint.lorlib"),
    ("varint.lor", include_str "../examples/plugins/varint.lor")]⟩

def client := (source.program? (P := fun _ => Plugin.Entry) Plugin.parse).get (by decide +kernel)

abbrev entry : Plugin.Entry := client.parsed

private def group : Block :=
  let test := Expr.bin .lt (.var "value") (.lit 128)
  let stop := Block.seq .skip (.branch (.cond test) (.seq .skip (.step .stop)) .skip)
  let digit := Expr.bin .bor (.bin .band (.var "value") (.lit 127)) (.lit 128)
  .seq (.seq stop (.step (.emit digit))) (.step (.assign "value" (.bin .shr (.var "value") (.lit 7))))

private def visit : Block :=
  let start := Block.seq .skip (.step (.assign "value" (.var "x")))
  .seq (.seq start (.scan (.times 4) group)) (.step (.emit (.var "value")))

private def body : Block :=
  .seq (.seq .skip (.scan (.each 0 "x") visit)) (.step (.assign "$result" (.lit 1)))

private theorem parsed : entry.provider.body = body := by kernel_rfl

private def Holds (e : Env) (s : Sink) (a : Word × List Word) :=
  e "value" = a.1 ∧ s.data = a.2

private def next (a : Word × List Word) : (Word × List Word) × Bool :=
  if a.1.toNat < 128 then (a,true)
  else ((a.1 >>> (7 : Nat),BitVec.ofNat 32 (128 + a.1.toNat % 128) :: a.2),false)

private theorem high (x : Word) :
    (x &&& 127#32) ||| 128#32 = BitVec.ofNat 32 (128 + x.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  have low : (x &&& 127#32).toNat = x.toNat % 128 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 7
  rw [BitVec.toNat_or,low,BitVec.toNat_ofNat (128 + x.toNat % 128),
    Nat.mod_eq_of_lt (show 128 + x.toNat % 128 < 2^32 by omega)]
  exact (Nat.or_two_pow_eq_add_of_lt (show x.toNat % 128 < 2^7 by omega)).trans (Nat.add_comm ..)

open scoped Fold.Steps in
private theorem group_step (rs : Readers) : Repeats rs group Holds next := by
  rintro f ⟨x,stack⟩ live ⟨value,out⟩
  have cmp : x < 128#32 ↔ x.toNat < 128 := BitVec.lt_def
  by_cases stop : x.toNat < 128 <;>
    simp [group,next,Holds,live,value,out,flag,cmp,stop,high]

private theorem complete (n : Nat) (x : Word) (stack : List Word) (fits : x.toNat < 128^(n+1)) :
    let r := repeatUntil next n (x,stack)
    r.1 :: r.2 = (digits x.toNat).reverse ++ stack := by
  induction n generalizing x stack with
  | zero =>
    have small : x.toNat < 128 := fits
    rw [digits,ite_eq_left small,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  | succ n ih =>
    by_cases stop : x.toNat < 128
    · rw [digits,ite_eq_left stop,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      simp [repeatUntil,next,stop]
    · have div : (x >>> (7 : Nat)).toNat = x.toNat / 128 := by
        rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have bound : (x >>> (7 : Nat)).toNat < 128^(n+1) := by
        rw [div]
        rw [Nat.pow_succ] at fits
        omega
      simp only [repeatUntil,next,stop,ite_false,Bool.false_eq_true]
      rw [digits,ite_eq_right stop,ih _ _ bound,div,List.reverse_cons,List.append_assoc]
      rfl

private def push (stack : List Word) (x : Word) := ((digits x.toNat).reverse ++ stack,false)

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) :
    ImplementsUntil rs "x" visit (fun _ s stack => s.data = stack) push := by
  rintro f stack x k live rfl
  let start := (f.write "x" x).write "value" x
  have init : Holds start.env start.sink (x,f.sink.data) := ⟨by simp [start],rfl⟩
  obtain ⟨⟨value,out⟩,cur,active⟩ := times (group_step rs) 4 start live init
  have fits : x.toNat < 128^(4+1) := by have := x.isLt; omega
  unfold start at value out cur active
  simp [visit,push,value,out,cur,active,complete 4 x f.sink.data fits]

private theorem records (xs stack : List Word) :
    foldUntil push stack xs = (encode xs).reverse ++ stack := by
  induction xs generalizing stack with
  | nil => simp [foldUntil,encode]
  | cons x xs ih => simp [foldUntil,push,ih,encode]

theorem run (ys : List Word) : entry.provider.run [ys] [] = (encode ys,1) := by
  let start := entry.provider.start [ys] []
  let out := exec [ys] (.scan (.each 0 "x") visit) start
  have data : out.sink.data = foldUntil push [] ys :=
    (scannedUntil (visit_step [ys]) 0 start 0 (a := []) rfl rfl).1
  unfold Func.run Func.pass
  rw [parsed]
  change (out.sink.data.reverse,1) = _
  simp [data,records]

theorem roundtrip (ys : List Word) :
    Varint.entry.provider.run [(entry.provider.run [ys] []).1] [] = (ys,1) := by
  rw [run,Varint.run]
  exact decode_encode ys

/-- Both public width certificates contribute. The decoder recovers
one word per record, while the encoder uses at most five bytes each. -/
theorem length (ys : List Word) :
    ys.length ≤ (encode ys).length ∧ (encode ys).length ≤ 5 * ys.length := by
  have upper := entry.provider.bounded [ys] [] ys.length (by simp)
  have lower := Varint.entry.provider.bounded [encode ys] [] (encode ys).length (by simp)
  have writes : ∀ n, entry.provider.width n = 5 * n := by kernel_rfl
  have reads : ∀ n, Varint.entry.provider.width n = n := by kernel_rfl
  rw [run,writes] at upper
  rw [Varint.run,decode_encode,reads] at lower
  exact ⟨lower,upper⟩

end Lorenz.Library.Varint.Encoder
