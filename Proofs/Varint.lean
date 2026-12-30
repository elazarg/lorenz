import Proofs.VarintCanonical
import Lorenz.Proof
import Lorenz.Proof.Client
import Lorenz.Plugin.Source
import Lorenz.Stream.Append
import Lorenz.Stream.Until

/-!
# Unsigned LEB128 from the parsed stream

The scan keeps the place value of the next group, stopping on the first
bad byte. A truncated final record also blocks publication. In either case
the scratch prefix contains precisely the earlier completed records.
-/
namespace Lorenz.Library.Varint
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def source : Named.Source :=
  ⟨"unvarint.lor", [
    ("../../lib/varint.lorlib", include_str "../lib/varint.lorlib"),
    ("unvarint.lor", include_str "../examples/plugins/unvarint.lor")]⟩

def client := (source.program? (P := fun _ => Plugin.Entry) Plugin.parse).get (by decide +kernel)

abbrev entry : Plugin.Entry := client.parsed

private def check : Expr :=
  let high := Expr.bin .band (.bin .eq (.var "scale") (.lit 268435456)) (.bin .gt (.var "x") (.lit 15))
  let overlong := Expr.bin .band (.bin .ne (.var "scale") (.lit 1)) (.bin .eq (.var "x") (.lit 0))
  .bin .bor (.bin .bor (.bin .gt (.var "x") (.lit 255)) high) overlong

private def reset (b : Block) : Block :=
  .seq (.seq b (.step (.assign "value" (.lit 0)))) (.step (.assign "scale" (.lit 1)))

private def visit : Block :=
  let reject := Block.seq (.seq .skip (.step (.assign "scale" (.lit 0)))) (.step .stop)
  let valid := Block.seq .skip (.branch (.cond check) reject .skip)
  let digit := Expr.bin .mul (.bin .band (.var "x") (.lit 127)) (.var "scale")
  let add := Block.seq valid (.step (.assign "value" (.bin .add (.var "value") digit)))
  let emit := reset (.seq .skip (.step (.emit (.var "value"))))
  let more := Block.seq .skip (.step (.assign "scale" (.bin .mul (.var "scale") (.lit 128))))
  .seq add (.branch (.cond (.bin .lt (.var "x") (.lit 128))) emit more)

private def body : Block :=
  .seq (.seq (reset .skip) (.scan (.each 0 "x") visit))
    (.step (.assign "$result" (.bin .eq (.var "scale") (.lit 1))))

private theorem parsed : entry.provider.body = body := by kernel_rfl

private structure State where
  scale : Nat
  value : Nat
  stack : List Word

private def step (a : State) (x : Word) : State × Bool :=
  if invalid a.scale x.toNat then ({a with scale := 0},true)
  else
    let v := a.value + a.scale * (x.toNat % 128)
    if x.toNat < 128 then (⟨1,0,BitVec.ofNat 32 v :: a.stack⟩,false)
    else (⟨a.scale * 128,v,a.stack⟩,false)

private def done (a : State) : List Word × Word :=
  (a.stack.reverse, if a.scale = 1 then 1 else 0)

private theorem records (xs : List Word) (a : State) :
    done (foldUntil step a xs) =
      (a.stack.reverse ++ (read a.scale a.value xs).1, (read a.scale a.value xs).2) := by
  induction xs generalizing a with
  | nil => simp [foldUntil,done,read]; rfl
  | cons x xs ih =>
    cases bad : invalid a.scale x.toNat with
    | true => simp [foldUntil,step,read,bad,done]
    | false =>
      by_cases small : x.toNat < 128 <;> simp [foldUntil,step,read,bad,small,ih]

private def Holds (e : Env) (s : Sink) (a : State) : Prop :=
  (a.scale = 0 ∨ Place a.scale) ∧ e "scale" = BitVec.ofNat 32 a.scale ∧
    e "value" = BitVec.ofNat 32 a.value ∧ s.data = a.stack

private theorem flag_or (a b : Bool) :
    flag a ||| flag b = flag (a || b) := by cases a <;> cases b <;> rfl

private theorem flag_and (a b : Bool) :
    flag a &&& flag b = flag (a && b) := by cases a <;> cases b <;> rfl

private theorem flag_zero (a : Bool) : flag a = 0#32 ↔ a = false := by cases a <;> decide

private theorem invalid_eq (s : Nat) (x : Word) (fits : s < 2^32) :
    (decide (255#32 < x) || ((BitVec.ofNat 32 s == 268435456#32) && decide (15#32 < x)) ||
      ((BitVec.ofNat 32 s != 1#32) && (x == 0#32))) = invalid s x.toNat := by
  apply Bool.eq_iff_iff.mpr
  simp [invalid,BitVec.lt_def,BitVec.toNat_eq,Nat.mod_eq_of_lt fits,or_assoc]

private theorem digit (s v : Nat) (x : Word) :
    BitVec.ofNat 32 v + (x &&& 127#32) * BitVec.ofNat 32 s =
      BitVec.ofNat 32 (v + s * (x.toNat % 128)) := by
  have group : x &&& 127#32 = BitVec.ofNat 32 (x.toNat % 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ofNat (x.toNat % 128),Nat.mod_eq_of_lt (show x.toNat % 128 < 2^32 by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 7
  rw [group,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.mul_comm]

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) : ImplementsUntil rs "x" visit Holds step := by
  rintro f ⟨s,v,stack⟩ x k live ⟨place,scale,value,out⟩
  change s = 0 ∨ Place s at place
  have fits : s < 2^32 := place.elim (fun h => by omega) Place.fits
  have cmp : x < 128#32 ↔ x.toNat < 128 := BitVec.lt_def
  cases bad : invalid s x.toNat with
  | true =>
    simp [visit,check,step,Holds,scale,value,out,live,flag_or,flag_and,flag_zero,invalid_eq s x fits,bad]
  | false =>
    by_cases stop : x.toNat < 128
    · simp [visit,check,reset,step,Holds,scale,value,out,live,flag_or,flag_and,flag_zero,
        invalid_eq s x fits,bad,cmp,stop,digit,Place]
    · have next : s * 128 = 0 ∨ Place (s * 128) :=
        place.imp (fun h => by rw [h,Nat.zero_mul]) (fun h => h.next bad (by omega))
      simp [visit,check,step,Holds,scale,value,out,live,flag_or,flag_and,flag_zero,
        invalid_eq s x fits,bad,cmp,stop,digit,next,BitVec.ofNat_mul]

/-- Exact result and validity word on every input, independent of
transport size limits. Inputs need not already be bytes. -/
theorem run (xs : List Word) : entry.provider.run [xs] [] = decode xs := by
  let start := ((entry.provider.start [xs] []).write "value" 0).write "scale" 1
  let out := exec [xs] (.scan (.each 0 "x") visit) start
  let final := foldUntil step ⟨1,0,[]⟩ xs
  have init : Holds start.env start.sink ⟨1,0,[]⟩ := ⟨.inr (.inl rfl),rfl,rfl,rfl⟩
  have finish : Holds out.env out.sink final := (scannedUntil (visit_step [xs]) 0 start 0 rfl init).1
  obtain ⟨place,scale,_,data⟩ := finish
  have fits : final.scale < 2^32 := place.elim (fun h => by omega) Place.fits
  have result : entry.provider.run [xs] [] = done final := by
    unfold Func.run Func.pass
    rw [parsed]
    change (out.sink.data.reverse,flag (out.env "scale" == 1)) = _
    rw [data,scale,done]
    simp [flag,BitVec.toNat_eq,Nat.mod_eq_of_lt fits]
  exact result.trans (records xs ⟨1,0,[]⟩)

theorem peak (xs : List Word) :
    (entry.provider.pass [xs] []).1.sink.high = (decode xs).1.length := by
  rw [Func.peak_eq _ _ _ (by rw [parsed]; rfl),run]

/-- Acceptance characterizes the exact canonical bytes, including
record boundaries, for every batch of unsigned words. -/
theorem accepted_iff (xs ys : List Word) :
    entry.provider.run [xs] [] = (ys,1) ↔ xs = encode ys := by
  rw [run,decode_iff]

theorem refused_iff (xs : List Word) :
    (entry.provider.run [xs] []).2 = 0 ↔ ¬ ∃ ys, xs = encode ys := by
  rw [run]
  constructor
  · rintro failed ⟨ys,rfl⟩
    simp [decode_encode] at failed
  · exact fun invalid => (decode_ok xs).resolve_right (fun h => invalid ⟨_,h⟩)

/-- Host refusal still spends the credit. A malformed message makes
no attempt to send, even if it starts with complete records. -/
theorem sent_iff (xs ys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (entry.run [xs] [] b calls host).sent = some ys ↔
      entry.admitted [xs.length] b = true ∧ 0 < calls ∧ xs = encode ys := by
  rw [Plugin.Entry.sent_iff,run]
  constructor
  · rintro ⟨admitted,valid,paid,rfl⟩
    exact ⟨admitted,paid,(decode_ok xs).resolve_left valid⟩
  · rintro ⟨admitted,paid,rfl⟩
    rw [decode_encode]
    exact ⟨admitted,by simp,paid,rfl⟩

end Lorenz.Library.Varint
