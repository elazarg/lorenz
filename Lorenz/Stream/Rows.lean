import Lorenz.Stream.Until

/-! A record view keeps the reader in word order. Check all declared
input shapes at entry, then schedule only complete rows. Field access
uses ordinary checked probes, with a private offset for each active loop. -/
namespace Lorenz.Stream.Rows
open Scalar

abbrev Views := List (Nat × List String)

def lengthKey (readers : List String) (i : Nat) : String :=
  "len(" ++ readers[i]?.getD "" ++ ")"

private def complete (readers : List String) (p : Nat × List String) : Expr :=
  .unary .not (.bin .mod (.var (lengthKey readers p.1)) (.lit (BitVec.ofNat 32 p.2.length)))

def shape (readers : List String) : Views → Expr
  | [] => .lit 1
  | p :: ps =>
    let valid := complete readers p
    if ps.isEmpty then valid else .bin .band valid (shape readers ps)

/-- An invalid reader bypasses the entire body, including any earlier emissions. -/
def protect (readers : List String) (inputs : Views) (body : Block) : Block :=
  if inputs.isEmpty then body else
    .branch (.cond (shape readers inputs)) body (.step (.assign "$result" (.lit 0)))

private def whole (rs : Readers) (p : Nat × List String) : Bool :=
  (readAt rs p.1).length % p.2.length == 0

def aligned (rs : Readers) (inputs : Views) : Bool := inputs.all (whole rs)

/-- Length words must still represent the immutable readers exactly.
Every parsed record has at most 64 fields. -/
def Sized (readers : List String) (inputs : Views) (rs : Readers) (f : Frame) : Prop :=
  ∀ p ∈ inputs, (f.env (lengthKey readers p.1)).toNat = (readAt rs p.1).length ∧
    p.2.length < 2^32

variable {readers : List String} {inputs : Views} {rs : Readers} {f : Frame}

theorem shape_eval (h : Sized readers inputs rs f) :
    (shape readers inputs).eval f.env = flag (aligned rs inputs) := by
  induction inputs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨len,fit⟩ := h p (by simp)
    have top : (complete readers p).eval f.env = flag (whole rs p) := by
      simp only [complete, Expr.eval, Expr.run, Un.eval, Bin.eval, whole]
      apply congrArg flag
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, BitVec.toNat_eq, beq_iff_eq]
      change (f.env (lengthKey readers p.1)).toNat % (p.2.length % 2^32) = 0 ↔ _
      rw [len,Nat.mod_eq_of_lt fit]
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases ps with
    | nil => simpa [shape,aligned] using top
    | cons q qs =>
      change (complete readers p).eval f.env &&& (shape readers (q::qs)).eval f.env =
        flag (whole rs p && aligned rs (q::qs))
      rw [top,tail]
      cases whole rs p <;> cases aligned rs (q::qs) <;> rfl

/-- An incomplete input invalidates the result and leaves the sink untouched,
even when a different reader would have produced a valid prefix. -/
theorem protect_exec (h : Sized readers inputs rs f) (present : inputs ≠ []) (body : Block) :
    Fold.exec rs (protect readers inputs body) f =
      if aligned rs inputs then Fold.exec rs body f else f.write "$result" 0 := by
  simp only [protect, List.isEmpty_iff, present, ite_false, Fold.exec_if, shape_eval h]
  cases aligned rs inputs <;> rfl

/-- Bind each field by probing its position in the current row. -/
def bind (i : Nat) (pos : String) (body : Block) : Nat → List String → Block
  | _, [] => body
  | k, key :: rest =>
    let atField := if k = 0 then Expr.var pos
      else .bin .add (.var pos) (.lit (BitVec.ofNat 32 k))
    .branch (.probe i atField key) (bind i pos body (k+1) rest) .skip

/-- The ordinal, when requested, is visible only during the visit.
An inner scan has its own offset, and a sibling resets the shared slot. -/
def scan (depth i : Nat) (keys : List String) (ordinal : Option String) (body : Block) : Block :=
  let pos := "$row" ++ toString depth
  let stride := Expr.lit (BitVec.ofNat 32 keys.length)
  let move := Block.step (.assign pos (.bin .add (.var pos) stride))
  let visit := match ordinal with
    | none => body
    | some x => .seq (.step (.assign x (.bin .div (.var pos) stride))) body
  .seq (.step (.assign pos (.lit 0)))
    (.scan (.rows i keys.length) (.seq (bind i pos visit 0 keys) move))

end Lorenz.Stream.Rows
