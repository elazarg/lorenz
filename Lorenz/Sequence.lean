import Lorenz.Interval
import Lorenz.Period

/-!
# Exact sequence prefixes and suffixes

Keep ordered input paths or a repeated pattern followed by a bounded suffix.
Forgetting the contents leaves separate length and spare-room facts.
-/
namespace Lorenz.Fact

variable {root : Tree} {xs : List (BitVec 32)} {s : Option Sequence}

/-- A newly allocated buffer has an exact empty prefix. -/
theorem Tracks.empty (root : Tree) : Tracks root (some ⟨.copies [],[]⟩) [] := by
  intro seq track
  cases track
  exact ⟨[],⟨by simp [fitsWords],0,rfl⟩,rfl,by simp [fitsWords]⟩

private def Sequence.append (s : Option Sequence) (ts : List Term) : Option Sequence := do
  let base ← s
  pack base.source (base.suffix ++ ts)

private theorem Tracks.append (h : Tracks root s xs) {ts : List Term} (valid : fitsWords root ts) :
    Tracks root (Sequence.append s ts) (xs ++ evalWords root ts) := by
  cases s with
  | none => exact untracked _ _
  | some base =>
    obtain ⟨ys, atPath, eq, fits⟩ := h base rfl
    have data := Tree.words.inj eq
    apply Sequence.pack_ok (src := base.source) (ts := base.suffix ++ ts)
    refine ⟨ys,atPath, by simp [data,evalWords],fun t ht => ?_⟩
    exact (List.mem_append.mp ht).elim (fits t) (valid t)

/-- If the new words break a pattern at the literal limit, summarize
the old contents alone. The new words can then start a separate tail. -/
def Sequence.extend (s : Option Sequence) (ts : List Term) : Option Sequence :=
  let combined := append s ts
  if combined.isSome then combined else append (period s) ts

theorem Tracks.extend (h : Tracks root s xs) {ts : List Term} (valid : fitsWords root ts) :
    Tracks root (Sequence.extend s ts) (xs ++ evalWords root ts) := by
  simp only [Sequence.extend]
  split
  · exact h.append valid
  · exact h.period.append valid

/-- Join ordered inputs while retaining a single exact suffix. A literal
between two input sequences cannot be represented by this domain.
Fresh buffers and their bounded literal suffixes remain useful when a
caller substitutes its own sequences for a callee's input paths. -/
def Sequence.join : Option Sequence → Option Sequence → Option Sequence
  | some ⟨.input p ps, []⟩, some ⟨.input q qs, ts⟩ =>
    if ps.length + qs.length + 2 ≤ limit ∧ ts.length ≤ limit then
      some ⟨.input p (ps ++ q :: qs), ts⟩
    else none
  | some ⟨.copies [], []⟩, b => b
  | a, some ⟨.copies [], ts⟩ => if ts.length ≤ limit then extend a ts else none
  | _, _ => none

theorem Sequence.inputs_append {p q : Path} {ps qs : List Path} {ys : List (BitVec 32)}
    (a : inputs root xs p ps) (b : inputs root ys q qs) :
    inputs root (xs ++ ys) p (ps ++ q :: qs) := by
  induction ps generalizing p xs with
  | nil => exact ⟨_,_,a,b,rfl⟩
  | cons r rs ih =>
    obtain ⟨us,vs,h,rest,rfl⟩ := a
    exact ⟨us,vs ++ ys,h,ih rest,List.append_assoc ..⟩

private theorem Tracks.literal {ts : List Term} (h : Tracks root (some ⟨.copies [],ts⟩) xs) :
    xs = evalWords root ts ∧ fitsWords root ts := by
  obtain ⟨_,⟨_,_,eq⟩,data,valid⟩ := h _ rfl
  exact ⟨by simpa [eq,evalWords] using Tree.words.inj data,valid⟩

theorem Tracks.join {a b : Option Sequence} {ys : List (BitVec 32)}
    (hx : Tracks root a xs) (hy : Tracks root b ys) :
    Tracks root (Sequence.join a b) (xs ++ ys) := by
  unfold Sequence.join
  split
  · split
    · obtain ⟨u,left,same,_⟩ := hx _ rfl
      obtain ⟨v,right,data,valid⟩ := hy _ rfl
      intro s eq
      cases eq
      refine ⟨u ++ v,Sequence.inputs_append left right,?_,valid⟩
      simp [Tree.words.inj same,Tree.words.inj data,evalWords]
    · exact untracked _ _
  · simpa [hx.literal.1,evalWords] using hy
  · split
    · rw [hy.literal.1]
      exact hx.extend hy.literal.2
    · exact untracked _ _
  · exact untracked _ _

/-- A nonempty sequence of whole blocks contains a final copy. Make
that copy literal so that pop and trim can use the ordinary rule. -/
def Sequence.expose : Option Sequence → Option Sequence
  | some ⟨.copies block,[]⟩ => some ⟨.copies block,block⟩
  | s => s

theorem Tracks.expose (h : Tracks root s xs) (pos : 1 ≤ xs.length) :
    Tracks root (Sequence.expose s) xs := by
  cases s with
  | none => exact h
  | some a =>
    rcases a with ⟨⟨_,_⟩|block,ts⟩
    · exact h
    cases ts with
    | cons => exact h
    | nil =>
      obtain ⟨pre,⟨fits,n,eq⟩,same,_⟩ := h _ rfl
      have val : xs = copiesOf (evalWords root block) n := by
        simpa [eq,evalWords] using Tree.words.inj same
      cases n with
      | zero => simp [val,copiesOf] at pos
      | succ n =>
        intro a ha
        cases ha
        exact ⟨_,⟨fits,n,rfl⟩,congrArg Tree.words (val.trans (copiesOf_succ ..)),fits⟩

/-- Removing a word inside the known suffix reveals both the prefix
and its last term. At the original input the two facts become unknown. -/
def Sequence.shorten : Option Sequence → Option Sequence
  | some s => if s.suffix.isEmpty then none else some { s with suffix := s.suffix.dropLast }
  | none => none

def Sequence.last (s : Option Sequence) : Mark :=
  match s.bind (fun a => a.suffix.getLast?) with
  | some t => .known t
  | none => .unknown

theorem Tracks.pop (h : Tracks root s xs) :
    Tracks root (Sequence.shorten s) xs.dropLast ∧
      ∀ x, xs.getLast? = some x → Holds root (Sequence.last s) (.atom x.toNat) := by
  cases s with
  | none => exact ⟨untracked _ _,fun _ _ => trivial⟩
  | some base =>
    cases last : base.suffix.getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp last
      simp [Sequence.shorten,Sequence.last,empty,Tracks,Holds]
    | some t =>
      obtain ⟨ts,eq⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨ys,src,data,fits⟩ := h base rfl
      have bound := fits t (by simp [eq])
      have words : xs = ys ++ evalWords root ts ++ [BitVec.ofNat 32 (t.eval root)] := by
        simpa [evalWords,eq] using Tree.words.inj data
      rw [words]
      constructor
      · simp only [Sequence.shorten, eq,List.dropLast_concat]
        have ne : (ts ++ [t]).isEmpty = false := by simp
        rw [ne]
        intro result same
        cases same
        refine ⟨ys,src,rfl,fun a ha => fits a ?_⟩
        rw [eq]
        exact List.mem_append_left _ ha
      · intro x found
        simp at found
        subst x
        simp only [Sequence.last,Option.bind_some,last]
        exact known_ok (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound])

end Lorenz.Fact

namespace Lorenz.Static.Transfer
open Fact

/-- Check the width before constructing a list. A zero-width fill
preserves the prefix even when the written word is unknown. -/
def copies (s : Option Sequence) (width value : Mark) : Option Sequence :=
  match s, exactAmount width with
  | some _, some (.lit n) =>
    if n = 0 then s
    else if n ≤ Sequence.limit then
      match exactAmount value with
      | some t => Sequence.extend s (List.replicate n t)
      | none => none
    else none
  | _, _ => none

theorem copies_ok {root : Tree} {xs : List (BitVec 32)} {s : Option Sequence}
    {w v : Mark} {n : Nat} {x : BitVec 32}
    (h : Tracks root s xs) (width : Holds root w (.atom n)) (value : Holds root v (.atom x.toNat)) :
    Tracks root (copies s w v) (xs ++ List.replicate n x) := by
  unfold copies
  split
  · rename_i k eq
    have len : k = n := exactAmount_ok width eq
    subst k
    split
    · rename_i zero
      simpa [zero] using h
    split
    · split
      · rename_i t known
        have eq := exactAmount_ok value known
        have fits : fitsWords root (List.replicate n t) := by
          intro u hu
          obtain ⟨_,rfl⟩ := List.mem_replicate.mp hu
          rw [eq]
          exact x.isLt
        simpa [evalWords,eq] using h.extend fits
      · exact untracked _ _
    · exact untracked _ _
  · exact untracked _ _

end Lorenz.Static.Transfer
