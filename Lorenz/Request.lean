import Lorenz.Variant

/-!
# Checked request

The named request rejects widths above its ceiling before reserving a
buffer. A success therefore carries the supplied word unchanged. A
refusal, whether from the ceiling or the allocator, retains the owner.
-/
namespace Lorenz.Named
open Static Store

def group (k b : Kind) : Code (.pair .word (.pair b k)) (.pair (.pair b .word) k) :=
  .seq .swap (.seq (.first .swap) (.seq .assoc .swap))

private def requestCode (k : Kind) (limit : Nat) :
    Code (.pair .word (.pair .buffer k)) (.sum (.pair .pending k) (.pair .buffer k)) :=
  let check := pureEdit (a := .pair .word (.pair .buffer k))
    (b := .sum (.pair .word (.pair .buffer k)) (.pair .buffer k))
    (fun x => if BitVec.toNat x.1 ≤ limit then .inl x else .inr x.2)
    (by
      intro x
      by_cases h : BitVec.toNat x.1 ≤ limit <;>
        simp [h, Kind.measure, Account.totals, pair, wordSize, sum] <;> repeat' constructor)
  .seq check (.branch (.seq (group k .buffer) (.seq (.first (.prim (.request limit))) .dist)) .inr)

private theorem request_run (k : Kind) (limit : Nat) (x : Word) (b : Buffer) (rest : k.denote)
    (s : Nat) :
    (requestCode k limit).code.run sem (x,b,rest) s =
      if x.toNat ≤ limit then
        ((b.reserve x.toNat s).elim (fun p => .inl (p,rest)) (fun a => .inr (a,rest)),
         b.reserveUsage x.toNat s)
      else (.inr (b,rest), .zero) := by
  by_cases h : x.toNat ≤ limit <;>
    simp only [requestCode, pureEdit, observedEdit, liftEdit, group, Block.seq, Block.branch, Block.prim,
      Block.first, Block.swap, Block.assoc, Block.dist, Block.inr, Block.leaf,
      Prog.run, Prog.thenRun, sem]
  · erw [ite_eq_left h, ite_eq_left h]
    let space := Demand.zero.remaining (Demand.zero.remaining s)
    let width := min x.toNat limit
    change ((b.reserve width space).elim (fun p => Sum.inl (p,rest)) (fun a => Sum.inr (a,rest)),
      Usage.zero.seq (Usage.zero.seq ((b.reserveUsage width space).seq .zero))) = _
    simp [width, space, Demand.remaining, Demand.zero, Nat.min_eq_left h, Buffer.reserve_valid]
    rfl
  · erw [ite_eq_right h, ite_eq_right h]
    rfl

/-- A width within the ceiling reaches the allocator. This implication
deliberately has no converse for a width rejected by the planner. -/
private theorem request_no_refusal (k : Kind) (limit : Nat) (x : Word) (b : Buffer)
    (rest : k.denote) (s : Nat) (le : x.toNat ≤ limit)
    (clear : Clear ((requestCode k limit).code.history sem observe (x,b,rest) s))
    (bad : b.reserve x.toNat s = .inr b) : False := by
  simp only [requestCode, pureEdit, observedEdit, liftEdit, group, Block.seq, Block.branch, Block.prim,
    Block.first, Block.swap, Block.assoc, Block.dist, Block.inr, Block.leaf, Prog.history,
    Prog.run, Prog.thenRun, sem, observe] at clear
  erw [ite_eq_left le] at clear
  change Clear ((Prog.prim (.reserve (min x.toNat limit))).history sem observe b
    (Demand.zero.remaining (Demand.zero.remaining s))) at clear
  simp [Demand.remaining, Demand.zero, Nat.min_eq_left le] at clear
  simp only [Prog.history,observe,sem,bad] at clear
  contradiction

open Fact

private def over (limit : Nat) (word : Mark) : Bool :=
  decide (limit < (Transfer.lower word).floor)

private theorem over_sound {root : Tree} {m : Mark} {limit n : Nat}
    (h : Holds root m (.atom n)) (yes : over limit m = true) : limit < n :=
  Nat.lt_of_lt_of_le (of_decide_eq_true yes)
    (Nat.le_trans (Amount.floor_le root _) (Transfer.lower_ok h))

private def certain (funded : Bool) (limit : Nat) (word spare : Mark) : Bool :=
  (decide (2^32 ≤ limit+1) || Transfer.covered word (.lit limit)) &&
    (funded || Transfer.covered word (Transfer.lower spare) ||
      (Amount.lit limit).le (Transfer.lower spare))

private theorem certain_sound {funded : Bool} {root : Tree} {m spare : Mark} {x : Word} {limit n : Nat}
    (h : Holds root m (.atom x.toNat)) (hb : Holds root spare (.atom n))
    (yes : certain funded limit m spare = true) : x.toNat ≤ limit ∧ (funded = false → x.toNat ≤ n) := by
  simp only [certain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at yes
  have le : x.toNat ≤ limit := by
    rcases yes.1 with large | covered
    · have := x.isLt
      omega
    · exact Transfer.covered_ok h covered
  refine ⟨le, fun no => Nat.le_trans ?_ (Transfer.lower_ok hb)⟩
  rcases yes.2 with (paid | exactWidth) | maximum
  · exact (Bool.false_ne_true (no.symm.trans paid)).elim
  · exact Transfer.covered_ok h exactWidth
  · exact Nat.le_trans le (Amount.le_sound maximum root)

private def requestFlowIf (limit : Nat) (funded : Bool) : Flow := fun m =>
  let success := Mark.inl (.pair (Transfer.pending m.snd.fst (Transfer.atMost m.fst limit)) m.snd.snd)
  let refusal := Mark.inr m.snd
  if over limit m.fst then [refusal]
  else if certain funded limit m.fst m.snd.fst.fst then [success]
  else [success,refusal]

def requestFlow (limit : Nat) : Flow := requestFlowIf limit false

private theorem request_sound (k : Kind) (limit : Nat) (funded : Bool)
    (a : Word × Buffer × k.denote) (s : Nat)
    (clear : funded = true → Clear ((requestCode k limit).code.history sem observe a s)) :
    Describes (requestFlowIf limit funded) ((Kind.pair .word (.pair .buffer k)).measure.view a)
      ((Kind.sum (.pair .pending k) (.pair .buffer k)).measure.view
        ((requestCode k limit).code.run sem a s).1) := by
  obtain ⟨x,b,rest⟩ := a
  erw [request_run k limit x b rest s]
  intro root m h
  change Holds root m (.pair (.atom x.toNat) (.pair (.pair (.atom b.spare) (.words b.data)) (k.measure.view rest))) at h
  have refuse (no : certain funded limit m.fst m.snd.fst.fst = false) :
      .inr m.snd ∈ requestFlowIf limit funded m := by
    unfold requestFlowIf
    split <;> simp [no]
  have fits := certain_sound (funded := funded) (x := x) (limit := limit) h.fst h.snd.fst.fst
  by_cases le : x.toNat ≤ limit
  · erw [ite_eq_left le]
    cases e : b.reserve x.toNat s with
    | inl p =>
      have valid : over limit m.fst = false :=
        Bool.eq_false_iff.mpr fun bad => Nat.not_lt_of_ge le (over_sound h.fst bad)
      refine ⟨.inl (.pair (Transfer.pending m.snd.fst (Transfer.atMost m.fst limit)) m.snd.snd), ?_, ?_⟩
      · simp only [requestFlowIf,valid,Bool.false_eq_true,ite_false]
        split <;> simp
      · exact ⟨Transfer.pending_ok h.snd.fst (Transfer.atMost_ok h.fst le) e, h.snd.snd⟩
    | inr old =>
      obtain ⟨eq,lt⟩ := (Buffer.refused_iff ..).mp e
      subst old
      have no : certain funded limit m.fst m.snd.fst.fst = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have unpaid : funded = false := Bool.eq_false_iff.mpr fun paid =>
          request_no_refusal k limit x b rest s le (clear paid) e
        have spare := (fits yes).2 unpaid
        have := b.fits
        unfold Buffer.spare at spare
        unfold Buffer.required at lt
        split at lt <;> omega
      exact ⟨.inr m.snd, refuse no, h.snd⟩
  · erw [ite_eq_right le]
    exact ⟨.inr m.snd, refuse (Bool.eq_false_iff.mpr (fun yes => le (fits yes).1)), h.snd⟩

/-- Keep the width test as well as the allocator in the comparison.
In particular, a rejected oversized word still takes the failure arm. -/
private theorem request_same (k : Kind) (limit : Nat) (a : Word × Buffer × k.denote)
    (s n : Nat) (eq : min a.1.toNat limit = min a.1.toNat n) :
    (requestCode k limit).code.run sem a s = (requestCode k n).code.run sem a s := by
  obtain ⟨w,b,rest⟩ := a
  change min w.toNat limit = min w.toNat n at eq
  have test : w.toNat ≤ limit ↔ w.toNat ≤ n := by omega
  erw [request_run k limit, request_run k n]
  simp only [test]

/-- The width check is part of this operation. A rejected expression
does not issue a smaller ticket and does not reach the allocator. -/
private def requestWitness (k : Kind) (limit : Nat) :
    Owner.Witness (Kind.pair .word (.pair .buffer k)).measure
      (Kind.sum (.pair .pending k) (.pair .buffer k)).measure (requestCode k limit).code where
  plan := .request limit
  sound := by
    rintro ⟨x,b,t⟩ s
    change Word at x
    change Buffer at b
    simp only [request_run, Kind.measure, pair, wordSize, bufferSize, Owner.Plan.eval,
      Owner.Plan.reserveAt_eq]
    split
    · cases b.reserve x.toNat s <;> rfl
    · rfl

def request (k : Kind) (limit : Nat) :
    Code (.pair .word (.pair .buffer k)) (.sum (.pair .pending k) (.pair .buffer k)) :=
  let p := requestCode k limit
  { p.withFlow (requestFlow limit) (fun a s => request_sound k limit false a s (by simp)) with
    owner? := some (requestWitness k limit)
    localPrice := LocalPrice.capped limit Prod.fst Mark.fst (fun _ _ _ h => h.fst)
      (fun n => (requestCode k n).code)
      (fun n => .leaf _ (requestCode k n).shape (requestFlow n)
        (fun a s => request_sound k n false a s (by simp)))
      (request_same k limit)
    -- Keep the two prices inside the checked width test. Giving
    -- the whole block one price would charge a refusal for copying.
    stepAnalysis := p.stepAnalysis
    releases := .closedIf p.code (requestFlowIf limit) (request_sound k limit) }

/-- A bounded expression always pays for computing and testing the width.
Both scoped and first-class dynamic requests use this same operation. -/
def issueDynamic (xs : Fields) (key : String) (e : Scalar.Expr) (n : Nat) :
    Except String (Shift xs) := do
  let p ← pick key .buffer xs
  let out := (key,Kind.sum .pending .buffer) :: p.rest
  return ⟨out, .seq (word xs e) (.seq (.second p.take) (.seq (request (layout p.rest) n)
    (.branch (.first .inl) (.first .inr))))⟩

def reserveChoice (xs : Fields) (key : String) (e : Scalar.Expr) (n : Nat) :
    Except String (Choice xs) := do
  let p ← issueDynamic xs key e n
  return Choice.after p (← casesOf p.ys key)

theorem reserveChoice.expansion {xs : Fields} {key : String} {e : Scalar.Expr} {n : Nat}
    {result : Choice xs} (ok : reserveChoice xs key e n = .ok result) :
    ∃ p : Shift xs, issueDynamic xs key e n = .ok p ∧
    ∃ c : Choice p.ys, casesOf p.ys key = .ok c ∧ result = Choice.after p c := by
  simp only [reserveChoice,bind,Except.bind,pure,Except.pure] at ok
  cases hp : issueDynamic xs key e n <;> rw [hp] at ok <;> try contradiction
  rename_i p
  refine ⟨p,rfl,?_⟩
  cases hc : casesOf p.ys key <;> simp only [hc] at ok <;> try contradiction
  exact ⟨_,rfl,(Except.ok.inj ok).symm⟩

end Lorenz.Named
