import Lorenz.Proof
import Lorenz.Proof.Client
import Lorenz.Plugin.Source
import Lorenz.Stream.Append
import Lorenz.Stream.Repeat

/-!
# Run-length decoding with a bounded repeat

Input alternates counts and values. Each complete pair with count from
one to eight contributes that many copies in order. A bad count stops
the scan. An unmatched count also makes the decoder refuse the input.
The emitted prefix remains in scratch in either case.
-/
namespace Lorenz.Library.Unpack
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def source : Named.Source := .single (include_str "../examples/plugins/unpack-repeat.lor")

def client := (source.program? (P := fun _ => Plugin.Entry) Plugin.parse).get (by decide +kernel)

abbrev entry : Plugin.Entry := client.parsed

private def phase (n : Word) : Block := .step (.assign "haveCount" (.lit n))
private def idle : Expr := .bin .eq (.var "haveCount") (.lit 0)
private def copies : Expr := .bin .min (.var "count") (.lit 8)
private def expand : Block :=
  .repeatWord "$repeat13" copies (.seq .skip (.step (.emit (.var "x"))))

private def visit : Block :=
  let invalid := Expr.bin .ge (.bin .sub (.var "x") (.lit 1)) (.lit 8)
  let count := Block.seq (.seq (.seq .skip (phase 1))
    (.branch (.cond invalid) (.seq .skip (.step .stop)) .skip))
    (.step (.assign "count" (.var "x")))
  let value := Block.seq (.seq .skip expand) (phase 0)
  .seq .skip (.branch (.cond idle) count value)

private def body : Block :=
  let init := Block.seq (.seq .skip (phase 0)) (.step (.assign "count" (.lit 0)))
  .seq (.seq init (.scan (.each 0 "x") visit)) (.step (.assign "$result" idle))

private theorem checked : entry.provider.body = body := by kernel_rfl

/-- A complete message consists of count/value pairs. -/
inductive Expands : List Word → List Word → Prop
  | empty : Expands [] []
  | pair {count value : Word} {xs ys : List Word}
      (lo : 1 ≤ count.toNat) (hi : count.toNat ≤ 8) (rest : Expands xs ys) :
      Expands (count :: value :: xs) (List.replicate count.toNat value ++ ys)

/-- The exact scratch prefix and the validity word, including on refusal. -/
def decode : List Word → List Word × Word
  | [] => ([], 1)
  | [_] => ([], 0)
  | c :: x :: xs =>
    if 1 ≤ c.toNat ∧ c.toNat ≤ 8 then
      let rest := decode xs
      (List.replicate c.toNat x ++ rest.1, rest.2)
    else ([], 0)

private theorem decode_ok (xs : List Word) :
    (decode xs).2 = 0 ∨ Expands xs (decode xs).1 := by
  match xs with
  | [] => exact .inr .empty
  | [_] => exact .inl rfl
  | c :: x :: tail =>
    rw [decode]
    split
    · rename_i ok
      exact (decode_ok tail).imp_right (.pair ok.1 ok.2)
    · exact .inl rfl

private theorem Expands.decode_eq {xs ys : List Word} (ok : Expands xs ys) :
    decode xs = (ys,1) := by
  induction ok with
  | empty => rfl
  | pair lo hi _ ih => simp [decode,lo,hi,ih]

private structure State where
  pending : Bool
  count : Word
  stack : List Word

private def step (s : State) (x : Word) : State × Bool :=
  if s.pending then
    (⟨false,s.count,List.replicate (min s.count.toNat 8) x ++ s.stack⟩, false)
  else if 1 ≤ x.toNat ∧ x.toNat ≤ 8 then
    (⟨true,x,s.stack⟩, false)
  else (⟨true,s.count,s.stack⟩, true)

private def done (s : State) := (s.stack.reverse, flag (!s.pending))

private theorem pairs (xs : List Word) (count : Word) (stack : List Word) :
    done (foldUntil step ⟨false,count,stack⟩ xs) =
      (stack.reverse ++ (decode xs).1, (decode xs).2) := by
  match xs with
  | [] => simp [foldUntil,done,decode,flag]
  | [c] =>
    by_cases ok : 1 ≤ c.toNat ∧ c.toNat ≤ 8 <;> simp [foldUntil,step,done,decode,flag,ok]
  | c :: x :: tail =>
    by_cases ok : 1 ≤ c.toNat ∧ c.toNat ≤ 8
    · simp [foldUntil,step,ok,decode,Nat.min_eq_left ok.2,pairs tail]
    · simp [foldUntil,step,ok,decode,done,flag]

private def Holds (e : Env) (s : Sink) (a : State) : Prop :=
  e "haveCount" = flag a.pending ∧ e "count" = a.count ∧ s.data = a.stack

/-- Subtraction wraps on a zero count, making the same unsigned test
reject both zero and counts above eight. -/
private theorem bad (x : Word) : 8#32 ≤ x - 1#32 ↔ ¬ (1 ≤ x.toNat ∧ x.toNat ≤ 8) := by
  by_cases z : x = 0
  · subst x
    decide
  have nz : x.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
  have pos : 1#32 ≤ x := BitVec.le_def.mpr (Nat.pos_of_ne_zero nz)
  rw [BitVec.le_def, BitVec.toNat_sub_of_le pos]
  change 8 ≤ x.toNat - 1 ↔ _
  omega

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) :
    ImplementsUntil rs "x" visit Holds step := by
  rintro f ⟨pending,count,stack⟩ x k live ⟨phaseOk,countOk,out⟩
  cases pending with
  | false =>
    by_cases valid : 1 ≤ x.toNat ∧ x.toNat ≤ 8 <;>
      simp [visit,phase,idle,step,Holds,flag,bad,valid,phaseOk,countOk,live,out]
  | true =>
    have h := repeat_emit rs (f.write "x" x) copies "$repeat13" "x" (by decide) live
    rw [← expand] at h
    obtain ⟨emits,keeps,cur,active⟩ := h
    have old := keeps "count" (by decide)
    have clamp : (if count ≤ 8#32 then count else 8#32).toNat = min count.toNat 8 := by
      split <;> rename_i cmp <;> simp [BitVec.le_def] at cmp ⊢ <;> omega
    simp [copies,countOk,clamp] at emits
    simp [visit,phase,idle,step,Holds,flag,phaseOk,old,cur,active,emits,out,countOk]

/-- The parsed stream agrees on every input with decoding whole pairs.
An incomplete final pair is rejected even though no count check failed. -/
theorem run (xs : List Word) : entry.provider.run [xs] [] = decode xs := by
  let start := ((entry.provider.start [xs] []).write "haveCount" 0).write "count" 0
  let out := exec [xs] (.scan (.each 0 "x") visit) start
  let final := foldUntil step ⟨false,0,[]⟩ xs
  have init : Holds start.env start.sink ⟨false,0,[]⟩ := ⟨rfl,rfl,rfl⟩
  have finish : Holds out.env out.sink final :=
    (scannedUntil (visit_step [xs]) 0 start 0 rfl init).1
  have result : entry.provider.run [xs] [] = done final := by
    unfold Func.run Func.pass
    rw [checked]
    change (out.sink.data.reverse, flag (out.env "haveCount" == 0)) = _
    rw [finish.1,finish.2.2,done]
    cases final.pending <;> rfl
  exact result.trans (pairs xs 0 [])

theorem accepted_iff (xs ys : List Word) :
    entry.provider.run [xs] [] = (ys,1) ↔ Expands xs ys := by
  rw [run]
  refine ⟨fun h => ?_, Expands.decode_eq⟩
  have ok := decode_ok xs
  simpa [h] using ok

theorem refused_iff (xs : List Word) :
    (entry.provider.run [xs] []).2 = 0 ↔ ¬ ∃ ys, Expands xs ys := by
  rw [run]
  constructor
  · rintro failed ⟨ys,ok⟩
    simp [ok.decode_eq] at failed
  · exact fun invalid => (decode_ok xs).resolve_right (fun ok => invalid ⟨_,ok⟩)

theorem peak (xs : List Word) :
    (entry.provider.pass [xs] []).1.sink.high = (decode xs).1.length := by
  rw [Func.peak_eq _ _ _ (by rw [checked]; rfl), run]

private theorem Expands.wellFormed {xs ys : List Word} (p : Expands xs ys) :
    xs.length % 2 = 0 ∧ ∀ i c, xs[2*i]? = some c → 1 ≤ c.toNat ∧ c.toNat ≤ 8 := by
  induction p with
  | empty => simp
  | pair lo hi _ ih =>
    refine ⟨by simp [Nat.add_mod,ih.1], ?_⟩
    intro i c h
    cases i with
    | zero =>
      simp at h
      subst c
      exact ⟨lo,hi⟩
    | succ i =>
      rw [Nat.mul_succ] at h
      exact ih.2 i c h

/-- A missing final value or a bad count anywhere invalidates the
message, even after an arbitrarily long valid prefix. -/
theorem malformed (xs : List Word)
    (bad : xs.length % 2 = 1 ∨ ∃ i c, xs[2*i]? = some c ∧ (c.toNat = 0 ∨ 8 < c.toNat)) :
    (entry.provider.run [xs] []).2 = 0 := by
  apply (refused_iff xs).mpr
  rintro ⟨_,ok⟩
  obtain ⟨even,counts⟩ := ok.wellFormed
  rcases bad with odd | ⟨i,c,hit,invalid⟩
  · omega
  · have := counts i c hit
    omega

/-- On admission a single call credit suffices to offer the exact
expansion, independently of the host's reply. -/
theorem sent_iff (xs ys : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (entry.run [xs] [] b calls host).sent = some ys ↔
      entry.admitted [xs.length] b = true ∧ 0 < calls ∧ Expands xs ys := by
  rw [Plugin.Entry.sent_iff,run]
  constructor
  · rintro ⟨admitted,valid,paid,rfl⟩
    exact ⟨admitted,paid,(decode_ok xs).resolve_left valid⟩
  · rintro ⟨admitted,paid,ok⟩
    rw [ok.decode_eq]
    exact ⟨admitted,by simp,paid,rfl⟩

end Lorenz.Library.Unpack
