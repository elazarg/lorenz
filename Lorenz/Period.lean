import Lorenz.Fact

/-!
# Repeated word blocks

A repeated prefix records its pattern but no copy count. The count can
be recovered from an independent length proof. In a loop the first
visit suggests a pattern, and the induction step must preserve it.
For unrolled code a proposed compression is checked by expansion.
-/
namespace Lorenz.Fact

variable {root : Tree} {xs : List (BitVec 32)} {s : Option Sequence}

@[simp] theorem copiesOf_succ {α : Type} (ys : List α) (n : Nat) :
    copiesOf ys (n+1) = copiesOf ys n ++ ys := by
  simp [copiesOf,List.replicate_succ']

@[simp] theorem copiesOf_length {α : Type} (ys : List α) (n : Nat) :
    (copiesOf ys n).length = n * ys.length := by
  induction n with
  | zero => simp [copiesOf]
  | succ n ih => simp [ih,Nat.succ_mul]

theorem evalWords_copies (root : Tree) (ts : List Term) (n : Nat) :
    evalWords root (copiesOf ts n) = copiesOf (evalWords root ts) n := by
  simp [evalWords,copiesOf,List.map_flatten]

/-- Look for a short pattern in a bounded literal suffix. For a loop
invariant the last copy must be complete. Check the whole decomposition
by expansion regardless of how the candidate was found. -/
private def compress (ts : List Term) (whole : Bool) : Option Sequence :=
  let index := (List.range (min ts.length Sequence.limit)).find? fun n =>
    (!whole || ts.length % (n+1) == 0) &&
      ts.drop (n+1) == ts.take (ts.length - (n+1))
  index.bind fun i =>
  let block := ts.take (i+1)
  let count := ts.length / (i+1)
  let tail := ts.drop (count*(i+1))
  if 0 < count ∧ tail.length ≤ Sequence.limit ∧ ts = copiesOf block count ++ tail
  then some ⟨.copies block,tail⟩ else none

private theorem compress_ok {whole : Bool} {ts : List Term} (valid : fitsWords root ts) :
    Tracks root (compress ts whole) (evalWords root ts) := by
  intro out ok
  unfold compress at ok
  rw [Option.bind_eq_some_iff] at ok
  obtain ⟨i,_,ok⟩ := ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checked
  obtain ⟨positive,_,eq⟩ := checked
  cases ok
  let block := ts.take (i+1)
  let count := ts.length / (i+1)
  let tail := ts.drop (count*(i+1))
  have split : ts = copiesOf block count ++ tail := eq
  refine ⟨copiesOf (evalWords root block) count,⟨?_,count,rfl⟩,?_,?_⟩
  · intro t ht
    apply valid t
    rw [split]
    exact List.mem_append_left _ (List.mem_flatten.mpr
      ⟨block,List.mem_replicate.mpr ⟨Nat.ne_of_gt positive,rfl⟩,ht⟩)
  · change Tree.words (evalWords root ts) = .words (_ ++ evalWords root tail)
    rw [← evalWords_copies]
    have append (a b : List Term) :
        evalWords root (a ++ b) = evalWords root a ++ evalWords root b := by simp [evalWords]
    rw [← append, ← split]
  · intro t ht
    apply valid t
    rw [split]
    exact List.mem_append_right _ ht

/-- Earlier transient visits can leave several identical blocks.
A later visit can preserve one period without preserving the batch. -/
def Sequence.period : Option Sequence → Option Sequence
  | some ⟨.copies [],ts⟩ => compress ts true
  | some ⟨.copies block,[]⟩ => some ⟨.copies block,[]⟩
  | _ => none

theorem Tracks.period (h : Tracks root s xs) : Tracks root (Sequence.period s) xs := by
  cases s with
  | none => exact untracked _ _
  | some a =>
    rcases a with ⟨⟨_,_⟩|block,ts⟩
    · exact untracked _ _
    cases block with
    | nil =>
      obtain ⟨pre,⟨_,n,eq⟩,same,valid⟩ := h _ rfl
      simp [evalWords] at eq
      rw [Tree.words.inj same,eq,List.nil_append]
      exact compress_ok valid
    | cons t block =>
      cases ts
      · exact h
      · exact untracked _ _

private theorem copiesOf_add {α : Type} (ys : List α) (m n : Nat) :
    copiesOf ys (m+n) = copiesOf ys m ++ copiesOf ys n := by
  induction n with
  | zero => simp [copiesOf]
  | succ n ih => rw [Nat.add_succ,copiesOf_succ,ih,copiesOf_succ,List.append_assoc]

/-- One transfer may append several copies, as happens when a
procedure returns a batch. Retain any short leftover suffix. -/
private def absorb : Origin → List Term → Option Sequence
  | .input .., _ => none
  | .copies block, ts =>
    if block.isEmpty then none else
    let count := ts.length / block.length
    let tail := ts.drop (count * block.length)
    if 0 < count ∧ tail.length ≤ Sequence.limit ∧ ts = copiesOf block count ++ tail
    then some ⟨.copies block,tail⟩ else none

private theorem absorb_ok {src : Origin} {ts : List Term}
    (h : Sequence.matchesAt ⟨src,ts⟩ root (.words xs)) :
    Tracks root (absorb src ts) xs := by
  cases src with
  | input => exact untracked _ _
  | copies block =>
    intro seq ok
    simp only [absorb] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i checked
    obtain ⟨_,_,eq⟩ := checked
    cases ok
    obtain ⟨pre,⟨fits,n,val⟩,same,valid⟩ := h
    let count := ts.length / block.length
    let tail := ts.drop (count * block.length)
    have law : ts = copiesOf block count ++ tail := eq
    refine ⟨copiesOf (evalWords root block) (n+count),⟨fits,_,rfl⟩,?_,?_⟩
    · have append (a b : List Term) :
          evalWords root (a ++ b) = evalWords root a ++ evalWords root b := by simp [evalWords]
      change Tree.words xs = .words (_ ++ evalWords root tail)
      rw [copiesOf_add,← evalWords_copies root block count,List.append_assoc,
        ← append,← law,← val]
      exact same
    · intro t ht
      apply valid t
      rw [law]
      exact List.mem_append_right _ ht

/-- Complete any copies in progress, keep a short literal suffix, or try
a checked compression of the words of an initially empty array. -/
def Sequence.pack (src : Origin) (ts : List Term) : Option Sequence :=
  match absorb src ts with
  | some s => some s
  | none =>
    if ts.length ≤ limit then some ⟨src,ts⟩
    else if src = .copies [] then compress ts false else none

theorem Sequence.pack_ok {src : Origin} {ts : List Term}
    (h : Sequence.matchesAt ⟨src,ts⟩ root (.words xs)) :
    Tracks root (pack src ts) xs := by
  unfold pack
  split
  · rename_i s eq
    rw [← eq]
    exact absorb_ok h
  split
  · intro a ha
    cases ha
    exact h
  split
  · rename_i eq
    subst src
    obtain ⟨pre,⟨_,n,eq⟩,same,fits⟩ := h
    simp [evalWords] at eq
    rw [Tree.words.inj same,eq,List.nil_append]
    exact compress_ok fits
  · exact untracked _ _

end Lorenz.Fact
