import Lorenz.Stream.ExitWidth
import Lorenz.Stream.SizeFacts

/-!
# A second width bound from a counted scan

Track words bounded by the longest reader or by a particular word argument.
A countdown initialized from such a word can pay for one scratch slot per
successful visit. When every path charges at most one such scan, its
bound also covers the whole pass, including writes on a rejected path.
-/
namespace Lorenz.Stream.Width.BySize
open Scalar
open Fold (exec)

open SizeFacts

variable {keys : Keys} {n : Nat} {f : Frame}

/-- Use the existing control-flow estimate for each visit. -/
private def width (b : Block) := (b.widthShape.bound false).bound

private theorem width_ok {b : Block} {k : Nat} (h : width b = .lit k) (rs : Readers) (f : Frame) :
    (exec rs b f).sink.high ≤ f.sink.high + k := by
  let m := (rs.map List.length).foldr max 0
  have le : ∀ xs ∈ rs, xs.length ≤ m :=
    fun _ hx => longest_le.mp (Nat.le_refl _) _ (List.mem_map_of_mem hx)
  have room := (b.validWidthShape rs (fun _ => m) (fun i => length_readAt rs i _ le) f 0).2
  rw [← Block.bound_priceAt, ← Formula.bound_eval,
    show (b.widthShape.bound false).bound = _ from h] at room
  exact room

private def potential (key : String) (f : Frame) := f.sink.high + (f.env key).toNat

/-- Each successful decrement releases one slot. A zero test, early
break or checkpoint can only reduce the remaining requirement. -/
private theorem visit {key : String} {b : Block} (same : b.preserves key = true)
    (unit : width b = .lit 1) (rs : Readers) (f : Frame) :
    potential key (exec rs (.seq (.step (.countDown key)) b) f) ≤ potential key f := by
  rw [Fold.exec_seq,Fold.exec_step,Act.apply]
  split
  · exact Nat.le_refl _
  · rename_i pos
    let t := f.write key (f.env key - 1)
    have nz : 0 < (f.env key).toNat := Nat.pos_of_ne_zero fun z => pos (BitVec.eq_of_toNat_eq z)
    have paid : potential key t + 1 = potential key f := by
      simp only [potential,t,Frame.env_write,ite_true,Fold.sink_write]
      rw [BitVec.toNat_sub_of_le (show (1 : Word) ≤ f.env key from BitVec.le_def.mpr nz)]
      change f.sink.high + ((f.env key).toNat - 1) + 1 = _
      omega
    dsimp only
    split
    · exact Nat.le_of_succ_le (Nat.le_of_eq paid)
    · change potential key (exec rs b t) ≤ _
      rw [← paid,potential,potential,b.env_eq key rs t same,Nat.add_right_comm t.sink.high]
      exact Nat.add_le_add_right (width_ok unit rs t) _

private theorem countdown {key : String} {b : Block} (same : b.preserves key = true)
    (unit : width b = .lit 1) (fuel : Nat) (rs : Readers) (f : Frame) :
    (exec rs (.scan (.times fuel) (.seq (.step (.countDown key)) b)) f).sink.high ≤
      f.sink.high + (f.env key).toNat := by
  let body := Block.seq (.step (.countDown key)) b
  let step : Code := .seq (.prim (.step (.advance (.times fuel)))) (body.code rs)
  let run := (guardRunning body.exits step).run sem
  have one (s : Frame) (k : Nat) : potential key (run s k).1 ≤ potential key s := by
    have adv : (Scan.times fuel).advance s = s := by unfold Scan.advance; split <;> rfl
    simp only [run,guardRunning_run]
    split
    · exact Nat.le_refl _
    · simp only [step,Prog.run,Prog.thenRun,sem,Act.apply,adv,Fold.exec_eq]
      exact visit same unit rs s
  have many (m : Nat) (s : Frame) (k : Nat) :
      potential key (Prog.iter run m s k).1 ≤ potential key s := by
    induction m generalizing s k with
    | zero => exact Nat.le_refl _
    | succ m ih => exact Nat.le_trans (ih _ ((run s k).2.cells.remaining k)) (one s k)
  have room := many fuel { f with cursors := ([],[]) :: f.cursors } 0
  exact Nat.le_trans (Nat.le_add_right ..) room

/-- Keys still bounded on exit, and the number of slots per input word. -/
private structure Estimate where
  keys : Keys
  rate : Nat

private def Covers (keys : Keys) (b : Block) (e : Estimate) : Prop :=
  ∀ (rs : Readers) (f : Frame) (n : Nat), Tracks keys n f →
    let t := exec rs b f
    Tracks e.keys n t ∧ t.sink.high ≤ f.sink.high + e.rate * n

private def guarded (keys : Keys) : Block → Bool
  | .scan (.times _) (.seq (.step (.countDown x)) b) =>
    keys.contains x && b.preserves x && width b == .lit 1
  | _ => false

private theorem guarded_ok {b : Block} (ok : guarded keys b = true)
    (rs : Readers) (h : Tracks keys n f) :
    (exec rs b f).sink.high ≤ f.sink.high + n := by
  unfold guarded at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
  exact Nat.le_trans (countdown ok.1.2 ok.2 _ rs f) (Nat.add_le_add_left (h _ ok.1.1) _)

/-- Scans and updates can invalidate word bounds. Retain only the
facts guaranteed by the independent preservation check. -/
private def atomic (keys : Keys) (b : Block) : Option Estimate :=
  let kept := keys.filter (fun x => b.preserves x)
  if width b == .lit 0 then some ⟨kept,0⟩
  else if guarded keys b then some ⟨kept,1⟩
  else none

private theorem atomic_ok {b : Block} {e : Estimate} (ok : atomic keys b = some e) :
    Covers keys b e := by
  intro rs f n h
  have kept := retained b rs h
  unfold atomic at ok
  dsimp only at ok
  split at ok
  · rename_i zero
    cases ok
    exact ⟨kept,by simpa only [Nat.zero_mul] using width_ok (eq_of_beq zero) rs f⟩
  split at ok <;> try contradiction
  rename_i yes
  cases ok
  exact ⟨kept,by simpa only [Nat.one_mul] using guarded_ok yes rs h⟩

private def join (p q : Estimate) : Estimate :=
  ⟨p.keys.filter q.keys.contains, max p.rate q.rate⟩

private theorem either {g : Test} {a b : Block} {p q : Estimate}
    (left : Covers (entering keys g) a p) (right : Covers (entering keys g) b q) :
    Covers keys (.branch g a b) (join p q) := by
  intro rs f n h
  have start := chosen g rs h
  have init := g.choose_sink rs f
  unfold exec
  simp only [Block.code,Prog.run,Prog.thenRun,sem]
  cases he : g.choose rs f with
  | inl s =>
    rw [he] at start init
    change s.sink = f.sink at init
    rw [Sum.elim_inl,Fold.exec_eq]
    obtain ⟨keep,room⟩ := left rs s n start
    rw [init] at room
    exact ⟨fun x hx => keep x (List.mem_filter.mp hx).1,
      Nat.le_trans room (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_left ..)) _)⟩
  | inr s =>
    rw [he] at start init
    change s.sink = f.sink at init
    rw [Sum.elim_inr,Fold.exec_eq]
    obtain ⟨keep,room⟩ := right rs s n start
    rw [init] at room
    exact ⟨fun x hx => keep x (List.contains_iff_mem.mp (List.mem_filter.mp hx).2),
      Nat.le_trans room (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_right ..)) _)⟩

/-- Add costs in sequence and take the larger branch cost. Only facts
shared by both branches survive the join. Scans handle their own breaks. -/
private def check (keys : Keys) : Block → Option Estimate
  | .step (.assign x e) => some ⟨assign keys x e,0⟩
  | .seq a b => if a.exits then none else do
    let p ← check keys a
    let q ← check p.keys b
    return ⟨q.keys,p.rate + q.rate⟩
  | .branch g a b => do
    let input := entering keys g
    return join (← check input a) (← check input b)
  | b => atomic keys b

private theorem sound {b : Block} {e : Estimate} (ok : check keys b = some e) :
    Covers keys b e := by
  induction b generalizing keys e with
  | skip | call | scan => exact atomic_ok ok
  | step a =>
    cases a with
    | assign x term =>
      cases ok
      exact fun _ _ _ h => ⟨assigned x term h, Nat.le_add_right ..⟩
    | _ => exact atomic_ok ok
  | seq a b ha hb =>
    rw [check] at ok
    split at ok <;> try contradiction
    rename_i active
    simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨p,left,q,right,rfl⟩ := ok
    intro rs f n h
    obtain ⟨keep,cost⟩ := ha left rs f n h
    obtain ⟨out,rest⟩ := hb right rs _ n keep
    simp only [Fold.exec_seq,Bool.eq_false_iff.mpr active,Bool.false_and,Bool.false_eq_true,
      ite_false,Nat.add_mul,← Nat.add_assoc]
    exact ⟨out,Nat.le_trans rest (Nat.add_le_add_right cost _)⟩
  | branch g a b ha hb =>
    simp only [check,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨p,left,q,right,rfl⟩ := ok
    exact either (ha left) (hb right)

/-- Use the same bounded analysis for each source of an upper bound. -/
private def limited (keys : Keys) (b : Block) : Bool :=
  (b.spend 512).isSome && match check keys b with
    | some e => decide (e.rate ≤ 1)
    | none => false

private theorem high {names params rs args b} (ok : limited keys b = true)
    (init : Tracks keys n (Frame.start names params rs args)) :
    (exec rs b (Frame.start names params rs args)).sink.high ≤ n := by
  have found := (Bool.and_eq_true_iff.mp ok).2
  split at found <;> try contradiction
  rename_i e hit
  have hi := (sound hit rs _ _ init).2
  have le := Nat.mul_le_mul_right n (of_decide_eq_true found : e.rate ≤ 1)
  simpa only [Frame.start,Sink.empty,Nat.one_mul,Nat.zero_add] using
    Nat.le_trans hi (Nat.add_le_add_left le _)

/-- Refine a constant scratch certificate only after proving the second
bound for all inputs, including passes that later reject their result. -/
def offer {names params b} (w : Width names params b) : Option (Width names params b) := do
  match cap : w.bill with
  | .lit k =>
    guard (0 < k)
    let keys := names.map fun s => "len(" ++ s ++ ")"
    if fresh : ∀ x ∈ keys, x ∉ params then
      if ok : limited keys b then
        return {
          inferred := .capped k
          witness := some .counted
          quote := .exact _
          valid := by
            intro rs args n hr
            have old := Nat.le_trans (w.valid rs args n hr) (w.quote.valid n)
            rw [show w.quote.bill = _ from cap] at old
            exact Nat.le_min.mpr ⟨high ok (start (names := names) (args := args) fresh hr),old⟩ }
      else none
    else none
  | _ => none

end Lorenz.Stream.Width.BySize

namespace Lorenz.Stream.Width.ByWord
open Scalar

/-- Check a bound by the unsigned value of parameter `i`. Parameters
precede all reader lengths in the initial frame, even on hand-built
terms. A duplicate name designates only its first occurrence. -/
def check (_names params : List String) (b : Block) (i : Nat) : Bool :=
  match params[i]? with
  | none => false
  | some x => params.idxOf? x == some i && BySize.limited [x] b

variable {names params : List String} {b : Block} {i : Nat}

theorem index (ok : check names params b i = true) : i < params.length := by
  apply Decidable.byContradiction
  intro h
  simp [check,List.getElem?_eq_none (Nat.le_of_not_lt h)] at ok

/-- The peak counts every write, including rolled-back segments. No
assumptions on reader lengths, data or final validity are required. -/
theorem sound (ok : check names params b i = true) (rs : Readers) (args : List Word)
    (arg : i < args.length) :
    (Fold.exec rs b (Frame.start names params rs args)).sink.high ≤ (args[i]?.getD 0).toNat := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨first,checked⟩ := Bool.and_eq_true_iff.mp ok
  exact BySize.high checked (SizeFacts.parameter (eq_of_beq first) rs args arg)

theorem pass {f : Func} (ok : check f.readers f.params f.body i = true)
    (rs : Readers) (args : List Word) (arg : i < args.length) :
    (f.pass rs args).1.sink.high ≤ (args[i]?.getD 0).toNat :=
  sound ok rs args arg

end Lorenz.Stream.Width.ByWord
