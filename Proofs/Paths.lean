import Lorenz.Proof
import Lorenz.Proof.Client
import Lorenz.Plugin.Source
import Lorenz.Stream.Until

/-!
# Selecting NUL-terminated paths

A checkpoint protects exactly the selected, completed records. The unfinished
name remains in scratch until its terminator either commits it or rolls it back.
-/
namespace Lorenz.Library.Paths
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def source : Named.Source :=
  ⟨"paths32.lor", [
    ("../../lib/paths.lorlib", include_str "../lib/paths.lorlib"),
    ("paths32.lor", include_str "../examples/plugins/paths32.lor")]⟩

def client := (source.program? (P := fun _ => Plugin.Entry) Plugin.parse).get (by decide +kernel)

abbrev entry : Plugin.Entry := client.parsed

private def invalidate : Block := .seq .skip (.step (.assign "valid" (.lit 0)))

private def terminate : Block :=
  let check := Block.seq .skip (.branch (.cond (.bin .eq (.var "length") (.lit 0))) invalidate .skip)
  let keep := Expr.bin .band (.bin .ge (.var "length") (.lit 4))
    (.bin .eq (.var "tail") (.var "suffix"))
  let finish := Block.seq check (.step (.finish keep))
  .seq (.seq finish (.step (.assign "length" (.lit 0)))) (.step (.assign "tail" (.lit 0)))

private def extend : Block :=
  let inc := Block.seq .skip (.step (.assign "length" (.bin .add (.var "length") (.lit 1))))
  .seq inc (.step (.assign "tail" (.bin .bor (.bin .shl (.var "tail") (.lit 8)) (.var "b"))))

private def visit : Block :=
  let check := Block.seq .skip (.branch (.cond (.bin .gt (.var "b") (.lit 255))) invalidate .skip)
  .seq (.seq check (.step (.emit (.var "b"))))
    (.branch (.cond (.bin .eq (.var "b") (.lit 0))) terminate extend)

private def body : Block :=
  let init := Block.seq (.seq .skip (.step (.assign "valid" (.lit 1))))
    (.step (.assign "length" (.lit 0)))
  let ready := Block.seq init (.step (.assign "tail" (.lit 0)))
  let result := Expr.bin .band (.var "valid") (.bin .eq (.var "length") (.lit 0))
  .seq (.seq ready (.scan (.each 0 "b") visit)) (.step (.assign "$result" result))

private theorem checked : entry.provider.body = body ∧
    entry.provider.readers = ["input"] ∧ entry.provider.params = ["suffix"] := by
  simp only [← Prod.mk.injEq]
  kernel_rfl

/-- The terminator is part of the encoded name, including when selected. -/
def encode (names : List (List Word)) : List Word := names.flatMap (· ++ [0])

/-- All completed names in input order and the unfinished final fragment. -/
structure Batch where
  names : List (List Word)
  pending : List Word

def Batch.read (a : Batch) (b : Word) : Batch :=
  if b = 0 then ⟨a.names ++ [a.pending], []⟩
  else ⟨a.names, a.pending ++ [b]⟩

def splitPaths (xs : List Word) : Batch := xs.foldl Batch.read ⟨[],[]⟩

def rolling (p : List Word) : Word := p.foldl (fun w x => (w <<< 8) ||| x) 0

private def len (p : List Word) := BitVec.ofNat 32 p.length

def keep (suffix : Word) (p : List Word) : Bool :=
  decide (len p ≥ 4) && rolling p == suffix

def selected (suffix : Word) (names : List (List Word)) : List Word :=
  encode (names.filter (keep suffix))

private def byte (x : Word) : Bool := decide (x ≤ 255)

private def clean (a : Batch) : Bool :=
  a.names.all (fun p => p.all byte && decide (len p ≠ 0)) && a.pending.all byte

/-- Scratch and validity are separate. A final unterminated fragment stays
in scratch. The count is taken modulo 2^32 on arbitrary source inputs. -/
def filter (xs : List Word) (suffix : Word) : List Word × Word :=
  let a := splitPaths xs
  (selected suffix a.names ++ a.pending, flag (clean a && len a.pending == 0))

private def Holds (suffix : Word) (e : Env) (s : Sink) (a : Batch) : Prop :=
  e "suffix" = suffix ∧ e "valid" = flag (clean a) ∧
  e "length" = len a.pending ∧ e "tail" = rolling a.pending ∧
  s.committed = selected suffix a.names ∧
  s.data.reverse = selected suffix a.names ++ a.pending

private def step (a : Batch) (b : Word) := (a.read b, false)

private theorem flag_and (a b : Bool) :
    flag a &&& flag b = flag (a && b) := by cases a <;> cases b <;> rfl

private theorem flag_zero (b : Bool) : flag b = 0#32 ↔ b = false := by
  cases b <;> decide

private theorem selected_last (suffix : Word) (ns : List (List Word)) (p : List Word) :
    selected suffix (ns ++ [p]) =
      if keep suffix p = false then selected suffix ns else selected suffix ns ++ (p ++ [0]) := by
  cases h : keep suffix p <;> simp [selected, encode, h]

private theorem len_next (p : List Word) (b : Word) : len (p ++ [b]) = len p + 1 := by
  simp [len, BitVec.ofNat_add]

private theorem rolling_next (p : List Word) (b : Word) :
    rolling (p ++ [b]) = (rolling p <<< 8) ||| b := by simp [rolling]

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) (suffix : Word) :
    ImplementsUntil rs "b" visit (Holds suffix) step := by
  rintro f ⟨names,p⟩ b k live ⟨arg,valid,length,tail,marked,out⟩
  by_cases zero : b = 0#32
  · subst b
    by_cases empty : len p = 0#32 <;>
      simp [visit, invalidate, terminate, Holds, step, Batch.read, arg, valid, length, tail,
        marked, out, live, flag_zero, flag_and, empty, clean, selected_last, keep,
        Sink.finish_committed, Sink.finish_data]
    all_goals decide
  · by_cases high : 255#32 < b
    · have bad : byte b = false := decide_eq_false (BitVec.not_le.mpr high)
      simp [visit, invalidate, extend, Holds, step, Batch.read, arg, length, tail, marked, out,
        live, flag_zero, zero, high, clean, bad, len_next, rolling_next]
      rfl
    · have good : byte b = true := decide_eq_true (BitVec.not_lt.mp high)
      simp [visit, invalidate, extend, Holds, step, Batch.read, arg, valid, length, tail,
        marked, out, live, flag_zero, zero, high, clean, good, len_next, rolling_next]

private theorem reads (xs : List Word) (a : Batch) :
    foldUntil step a xs = xs.foldl Batch.read a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [foldUntil,step,ih]

/-- A failed match rolls the entire pending name and terminator back to
the checkpoint. No later path can disturb a committed name. -/
theorem pass (xs : List Word) (suffix : Word) :
    let f := (entry.provider.pass [xs] [suffix]).1
    let a := splitPaths xs
    f.sink.committed = selected suffix a.names ∧
    (f.sink.data.reverse, f.env "$result") = filter xs suffix := by
  let init := Frame.start ["input"] ["suffix"] [xs] [suffix]
  let start := ((init.write "valid" 1).write "length" 0).write "tail" 0
  let out := exec [xs] (.scan (.each 0 "b") visit) start
  have ready : Holds suffix start.env start.sink ⟨[],[]⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have done : Holds suffix out.env out.sink (splitPaths xs) := by
    have h := (scannedUntil (visit_step [xs] suffix) 0 start 0 rfl ready).1
    rw [reads] at h
    exact h
  obtain ⟨_,valid,length,_,committed,data⟩ := done
  unfold Func.pass Func.start
  rw [checked.1,checked.2.1,checked.2.2]
  refine ⟨committed, ?_⟩
  change (out.sink.data.reverse, out.env "valid" &&& flag (out.env "length" == 0)) = _
  rw [data,valid,length,flag_and]
  rfl

theorem run (xs : List Word) (suffix : Word) :
    entry.provider.run [xs] [suffix] = filter xs suffix := (pass xs suffix).2

/-- An unterminated fragment is speculative even when it matches the suffix. -/
theorem scratch (xs : List Word) (suffix : Word) :
    (entry.provider.run [xs] [suffix]).1 =
      (entry.provider.pass [xs] [suffix]).1.sink.committed ++ (splitPaths xs).pending := by
  rw [run, (pass xs suffix).1]
  rfl

/-- A file name is nonempty. NUL is reserved for the separator. -/
def IsPath (p : List Word) : Prop :=
  p ≠ [] ∧ ∀ b ∈ p, b ≠ 0 ∧ b.toNat ≤ 255

def Valid (xs : List Word) : Prop :=
  ∃ names, xs = encode names ∧ ∀ p ∈ names, IsPath p

private theorem decompose (xs : List Word) :
    let a := splitPaths xs
    encode a.names ++ a.pending = xs ∧ (∀ p ∈ a.names, 0 ∉ p) ∧ 0 ∉ a.pending := by
  obtain ⟨ys,rfl⟩ : ∃ ys, xs = ys.reverse := ⟨xs.reverse, (List.reverse_reverse _).symm⟩
  induction ys with
  | nil => simp [splitPaths,encode]
  | cons x ys ih =>
    obtain ⟨eq,nz,last⟩ := ih
    have snoc : splitPaths (x :: ys).reverse = (splitPaths ys.reverse).read x := by
      simp [splitPaths]
    dsimp only
    rw [snoc,List.reverse_cons]
    constructor
    · by_cases z : x = 0#32 <;>
        simpa [Batch.read,z,encode] using congrArg (· ++ [x]) eq
    · by_cases z : x = 0#32
      · simp [Batch.read,z]
        rintro p (h|rfl)
        · exact nz p h
        · exact last
      · simp [Batch.read,z,Ne.symm z]
        exact ⟨nz,last⟩

private theorem read_path (p : List Word) (nz : 0 ∉ p) (a : Batch) :
    p.foldl Batch.read a = ⟨a.names, a.pending ++ p⟩ := by
  induction p generalizing a with
  | nil => simp
  | cons x p ih =>
    have hx : x ≠ 0#32 := fun h => nz (h ▸ List.mem_cons_self ..)
    rw [List.foldl_cons, ih (fun h => nz (List.mem_cons_of_mem _ h))]
    simp [Batch.read,hx]

theorem split_encode (names : List (List Word)) (ok : ∀ p ∈ names, IsPath p) :
    splitPaths (encode names) = ⟨names,[]⟩ := by
  have parse (prev : List (List Word)) :
      (encode names).foldl Batch.read ⟨prev,[]⟩ = ⟨prev ++ names,[]⟩ := by
    induction names generalizing prev with
    | nil => simp [encode]
    | cons p ps ih =>
      have nz : 0 ∉ p := fun h => (ok p (by simp)).2 _ h |>.1 rfl
      change ((p ++ [0]) ++ encode ps).foldl _ _ = _
      rw [List.foldl_append, List.foldl_append, read_path p nz]
      simp [Batch.read, ih (fun q h => ok q (List.mem_cons_of_mem _ h))]
  exact parse []

private theorem shorter (names : List (List Word)) (p : List Word) (h : p ∈ names) :
    p.length ≤ (encode names).length := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
  simp only [encode,List.flatMap_append,List.flatMap_cons,List.length_append]
  omega

private theorem len_eq_zero (p : List Word) (small : p.length < 2^32) :
    len p = 0 ↔ p = [] := by
  rw [BitVec.toNat_eq, len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp

private theorem byte_iff (b : Word) : byte b = true ↔ b.toNat ≤ 255 := by
  rw [byte, decide_eq_true_eq, BitVec.le_def]
  rfl

private theorem clean_iff (xs : List Word) (small : xs.length < 2^32) :
    (clean (splitPaths xs) && len (splitPaths xs).pending == 0) = true ↔
      (splitPaths xs).pending = [] ∧ ∀ p ∈ (splitPaths xs).names, IsPath p := by
  obtain ⟨eq,nz,_⟩ := decompose xs
  rw [← eq,List.length_append] at small
  have sp (p : List Word) (hp : p ∈ (splitPaths xs).names) : p.length < 2^32 :=
    Nat.lt_of_le_of_lt (shorter _ p hp) (by omega)
  simp only [clean, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, byte_iff]
  rw [len_eq_zero _ (by omega)]
  constructor
  · rintro ⟨⟨ok,_⟩,last⟩
    refine ⟨last,fun p hp => ⟨?_,fun b hb => ⟨?_,(ok p hp).1 b hb⟩⟩⟩
    · exact mt (len_eq_zero p (sp p hp)).mpr (ok p hp).2
    · intro h
      exact nz p hp (h ▸ hb)
  · rintro ⟨empty,ok⟩
    refine ⟨⟨fun p hp => ⟨fun b hb => ((ok p hp).2 b hb).2, ?_⟩,?_⟩,empty⟩
    · exact mt (len_eq_zero p (sp p hp)).mp (ok p hp).1
    · simp [empty]

private theorem flag_one (b : Bool) : flag b = 1 ↔ b = true := by cases b <;> decide

theorem valid_iff (xs : List Word) (suffix : Word) (small : xs.length < 2^32) :
    (entry.provider.run [xs] [suffix]).2 = 1 ↔ Valid xs := by
  rw [run]
  change flag (clean (splitPaths xs) && len (splitPaths xs).pending == 0) = 1 ↔ _
  rw [flag_one, clean_iff xs small]
  constructor
  · rintro ⟨last,ok⟩
    refine ⟨_,?_,ok⟩
    simpa only [last,List.append_nil] using (decompose xs).1.symm
  · rintro ⟨names,rfl,ok⟩
    rw [split_encode names ok]
    exact ⟨rfl,ok⟩

theorem refused_iff (xs : List Word) (suffix : Word) (small : xs.length < 2^32) :
    (entry.provider.run [xs] [suffix]).2 = 0 ↔ ¬ Valid xs := by
  rw [← valid_iff xs suffix small, run]
  unfold filter
  dsimp only
  unfold flag
  split <;> decide

/-- An independent four-byte suffix test, most significant byte first. -/
def matchesSuffix (suffix : Word) (p : List Word) : Bool :=
  match p.reverse with
  | d :: c :: b :: a :: _ => ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d) == suffix
  | _ => false

theorem rolling_four (p : List Word) (a b c d : Word) :
    rolling (p ++ [a,b,c,d]) = (a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d := by
  simp only [rolling,List.foldl_append,List.foldl_cons,List.foldl_nil,
    BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add]
  rw [BitVec.shiftLeft_eq_zero (show 32 ≤ 8+8+8+8 by decide), BitVec.zero_or]

theorem keep_eq (suffix : Word) (p : List Word) (small : p.length < 2^32) :
    keep suffix p = matchesSuffix suffix p := by
  have enough : len p ≥ 4 ↔ 4 ≤ p.length := by
    change 4#32 ≤ len p ↔ _
    rw [BitVec.le_def,len,BitVec.toNat_ofNat p.length,Nat.mod_eq_of_lt small]
    rfl
  unfold keep
  have eq : decide (len p ≥ 4) = decide (4 ≤ p.length) := decide_eq_decide.mpr enough
  rw [eq]
  obtain ⟨r,rfl⟩ : ∃ r, p = r.reverse := ⟨p.reverse,(List.reverse_reverse p).symm⟩
  unfold matchesSuffix
  simp only [List.length_reverse, List.reverse_reverse]
  match r with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | d::c::b::a::rs =>
    rw [show (d::c::b::a::rs).reverse = rs.reverse ++ [a,b,c,d] by simp, rolling_four]
    simp

private theorem selected_eq (xs : List Word) (suffix : Word) (small : xs.length < 2^32) :
    selected suffix (splitPaths xs).names =
      encode ((splitPaths xs).names.filter (matchesSuffix suffix)) := by
  rw [← (decompose xs).1,List.length_append] at small
  apply congrArg encode
  exact List.filter_congr fun p h =>
    keep_eq suffix p (Nat.lt_of_le_of_lt (shorter _ p h) (by omega))

/-- Even on malformed input, the checkpoint excludes the unfinished name.
It contains exactly the complete records passing the packed word test. -/
theorem checkpoint (xs : List Word) (suffix : Word) (small : xs.length < 2^32) :
    (entry.provider.pass [xs] [suffix]).1.sink.committed =
      encode ((splitPaths xs).names.filter (matchesSuffix suffix)) :=
  (pass xs suffix).1.trans (selected_eq xs suffix small)

/-- On a valid batch the output contains exactly the matching records, in
order and with their original terminators. The empty batch is valid. -/
theorem accepted_iff (xs ys : List Word) (suffix : Word) (small : xs.length < 2^32) :
    entry.provider.run [xs] [suffix] = (ys,1) ↔
      ∃ names, xs = encode names ∧ (∀ p ∈ names, IsPath p) ∧
        ys = encode (names.filter (matchesSuffix suffix)) := by
  have exactOutput (names : List (List Word)) (eq : xs = encode names)
      (ok : ∀ p ∈ names, IsPath p) :
      (entry.provider.run [xs] [suffix]).1 = encode (names.filter (matchesSuffix suffix)) := by
    rw [scratch,checkpoint xs suffix small,eq,split_encode names ok,List.append_nil]
  constructor
  · intro success
    obtain ⟨names,eq,ok⟩ := (valid_iff xs suffix small).mp (congrArg Prod.snd success)
    exact ⟨names,eq,ok,(congrArg Prod.fst success.symm).trans (exactOutput names eq ok)⟩
  · rintro ⟨names,eq,ok,rfl⟩
    exact Prod.ext (exactOutput names eq ok) ((valid_iff xs suffix small).mpr ⟨names,eq,ok⟩)

end Lorenz.Library.Paths
