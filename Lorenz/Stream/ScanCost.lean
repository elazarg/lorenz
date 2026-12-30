import Lorenz.Stream.Countdown
import Lorenz.Stream.SizeFacts

/-!
# Charging a countdown by an input bound

For fuel `k+1`, at most `min(n,k+1)` visits execute the body and
`1 + min(n,k)` attempts test the counter. The final attempt may see
zero. Separating tests from bodies avoids charging an extra iteration
at either end. The same proof works with a reader or a word as the
source of `n`.
-/
namespace Lorenz.Stream.ScanCost
open Scalar SizeFacts
open Loan (Bound)
open Fold (exec)

def charge : Nat → Nat → Bound
  | 0, _ => .lit 1
  | k+1, body => ((Bound.mul (.lit body) (.capped (k+1))).plus
      (.mul (.lit 2) (.capped k))).plus (.lit 3)

theorem charge_ok (fuel body : Nat) {v n : Nat} (ok : v ≤ n) :
    1 + (min v fuel * (2 + body) + if v < fuel then 2 else 0) ≤ (charge fuel body).eval n := by
  apply Nat.le_trans _ ((charge fuel body).mono ok)
  cases fuel with
  | zero => simp [charge,Bound.eval]
  | succ k =>
    simp only [charge,Bound.eval_plus,Bound.eval,Nat.mul_add,
      Nat.mul_comm body (min v (k+1))]
    split <;> omega

private theorem constant {b : Block} {k : Nat} (h : (b.bound true).bound = .lit k)
    (rs : Readers) (f : Frame) (s : Nat) :
    ((b.code rs).run sem f s).2.Le (.tick k) := by
  let n := (rs.map List.length).foldr max 0
  have limit : ∀ xs ∈ rs, xs.length ≤ n :=
    fun xs hx => longest_le.mp (Nat.le_refl _) _ (List.mem_map_of_mem hx)
  have cost := (b.valid rs n limit f s).1
  rw [← Formula.bound_eval,h] at cost
  exact cost

/-- Only pass on facts valid at the end of this entire block. -/
private structure Estimate (keys : Keys) (b : Block) where
  kept : Keys
  bill : Bound
  tightened : Bool
  valid : ∀ (rs : Readers) (f : Frame) (s n : Nat), Tracks keys n f →
    Tracks kept n (exec rs b f) ∧
      ((b.code rs).run sem f s).2.Le (.tick (bill.eval n))

variable {keys : Keys} {a b : Block}

private def fixed (keys : Keys) (b : Block) : Option (Estimate keys b) :=
  match h : (b.bound true).bound with
  | .lit k => some ⟨keys.filter b.preserves, .lit k, false, fun rs f s _ given =>
      ⟨retained b rs given,constant h rs f s⟩⟩
  | _ => none

private def counted (keys : Keys) (fuel : Nat) (x : String) (b : Block) :
    Option (Estimate keys (.scan (.times fuel) (.seq (.step (.countDown x)) b))) := do
  if hx : x ∈ keys then
    if safe : b.preserves x then
      match h : (b.bound true).bound with
      | .lit k =>
        let scan := Block.scan (.times fuel) (.seq (.step (.countDown x)) b)
        return {
          kept := keys.filter scan.preserves
          bill := charge fuel k
          tightened := true
          valid := fun rs f s _ given =>
            ⟨retained scan rs given, (countdown_work_of safe fuel rs f s
              (constant h rs)).trans (Usage.tick_mono (charge_ok fuel k (given x hx)))⟩ }
      | _ => none
    else none
  else none

private def seq (ha : a.exits = false) (p : Estimate keys a) (q : Estimate p.kept b) :
    Estimate keys (.seq a b) where
  kept := q.kept
  bill := p.bill.plus q.bill
  tightened := p.tightened || q.tightened
  valid := by
    intro rs f s n h
    obtain ⟨first,paid⟩ := p.valid rs f s n h
    obtain ⟨last,rest⟩ := q.valid rs _ (((a.code rs).run sem f s).2.cells.remaining s) n first
    simp only [Fold.exec_seq,ha,Bool.false_and,Bool.false_eq_true,ite_false,
      Block.code,guardRunning,Prog.run,Prog.thenRun,Fold.exec_eq,Bound.eval_plus]
    exact ⟨last,by rw [← Usage.tick_seq]; exact Usage.seq_mono paid rest⟩

private def either (g : Test) (p : Estimate (entering keys g) a)
    (q : Estimate (entering keys g) b) : Estimate keys (.branch g a b) where
  kept := p.kept.filter q.kept.contains
  bill := (Bound.lit g.cost).plus (p.bill.choice q.bill)
  tightened := p.tightened || q.tightened
  valid := by
    intro rs f s n h
    have given := chosen g rs h
    simp only [exec,Block.code,Prog.run,Prog.thenRun,sem,Bound.eval_plus,Bound.eval_choice,
      Bound.eval,← Usage.tick_seq]
    cases he : g.choose rs f with
    | inl u =>
      rw [he] at given
      obtain ⟨kept,paid⟩ := p.valid rs u ((Usage.tick g.cost).cells.remaining s) n given
      simp only [Sum.elim_inl,Fold.exec_eq]
      exact ⟨fun x hx => kept x (List.mem_filter.mp hx).1,
        Usage.seq_mono (.refl _) (paid.trans (Usage.tick_mono (Nat.le_max_left ..)))⟩
    | inr u =>
      rw [he] at given
      obtain ⟨kept,paid⟩ := q.valid rs u ((Usage.tick g.cost).cells.remaining s) n given
      simp only [Sum.elim_inr,Fold.exec_eq]
      exact ⟨fun x hx => kept x (List.contains_iff_mem.mp (List.mem_filter.mp hx).2),
        Usage.seq_mono (.refl _) (paid.trans (Usage.tick_mono (Nat.le_max_right ..)))⟩

private def check (keys : Keys) : (b : Block) → Option (Estimate keys b)
  | .step (.assign x e) =>
    some ⟨assign keys x e, .lit (e.cost+1), false, fun _ _ _ _ h =>
      ⟨assigned x e h,.refl _⟩⟩
  | .seq a b => do
    if active : a.exits = false then
      let p ← check keys a
      return seq active p (← check p.kept b)
    else fixed keys (.seq a b)
  | .branch g a b => do
    let input := entering keys g
    return either g (← check input a) (← check input b)
  | .scan (.times fuel) (.seq (.step (.countDown x)) b) =>
    counted keys fuel x b <|> fixed keys _
  | b => fixed keys b

/-- The proof only needs an initial bound on the tracked variables.
In particular a single word argument need not bound every reader. -/
def infer (keys : Keys) (b : Block) : Option Bound := do
  guard (b.spend 512).isSome
  let e ← check keys b
  guard e.tightened
  return e.bill

theorem sound {bill : Bound} (ok : infer keys b = some bill)
    (rs : Readers) (f : Frame) (s n : Nat) (h : Tracks keys n f) :
    ((b.code rs).run sem f s).2.Le (.tick (bill.eval n)) := by
  simp only [infer,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,_,e,_,_,_,rfl⟩ := ok
  exact (e.valid rs f s n h).2

/-- If an assignment could shadow a length token we keep the structural
offer. This check also applies to a manually constructed function. -/
def bySize (names params : List String) (b : Block) : Option (Work names params b) := do
  let keys := names.map fun x => "len(" ++ x ++ ")"
  if fresh : ∀ x ∈ keys, x ∉ params then
    match eq : infer keys b with
    | some bill => return ⟨bill, fun rs args n size =>
        sound eq rs _ 0 n (start (args := args) fresh size)⟩
    | none => none
  else none

end Lorenz.Stream.ScanCost
