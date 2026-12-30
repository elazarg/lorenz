import Lorenz.Replace
import Lorenz.Scope
import Lorenz.Owner.Produce
import Lorenz.Stream.Fast
import Lorenz.Stream.Copy
import Lorenz.Loan
import Lorenz.Loan.Meter
import Lorenz.Stream.Meter

/-!
# Lexical loans

A read-only loan can use its primary array again as a reader. Mutable
loans and streams reject such aliases at the call site. A successful stream
receives a real pending owner. Its write consumes that owner's credit.
-/
namespace Lorenz.Named
open Static Store

private theorem max_le (rs : List (List Word)) (n x : Nat)
    (start : x ≤ n) (bound : ∀ ys ∈ rs, ys.length ≤ n) :
    rs.foldl (fun a b => max a b.length) x ≤ n := by
  induction rs generalizing x with
  | nil => exact start
  | cons b rs ih =>
    exact ih _ (Nat.max_le.mpr ⟨start, bound b (by simp)⟩)
      (fun ys h => bound ys (by simp [h]))

/-- A call may mention the entry spare capacity of its target. Snapshot it as
a lexical word because reserving between stream passes can change capacity.
Length remains constant until commit. Neither view duplicates the owner. -/
def pickLoan (key : String) (xs : Fields) : Except String (Pick xs .buffer) := do
  let p ← pick key .buffer xs
  let snapshot := observedEdit (a := .buffer) (b := .pair .buffer .word)
    (fun b => (b, BitVec.ofNat 32 b.spare))
    (by intro b; simp [Kind.measure, Account.totals, pair, wordSize])
    (fun m => [.pair m .unknown])
    (fun _ _ _ ok => ⟨_, List.mem_singleton_self _, ok, trivial⟩)
  let snapshot := { snapshot with owner? := some ⟨.snapshot, fun _ _ => rfl⟩ }
  return ⟨(s!"{key}.spare",.word) :: p.rest,
    .seq p.take (.seq (.first snapshot) .assoc),
    .seq (.second (eraseWord (layout p.rest))) p.put⟩

private def arity : Scalar.Args → Nat
  | .nil => 0
  | .cons _ rest => arity rest + 1

private theorem arity_run (args : Scalar.Args) (vars : Scalar.Env) :
    (args.run vars).1.length = arity args := by
  cases args with
  | nil => rfl
  | cons _ rest => simp [Scalar.Args.run, arity, arity_run rest vars]

/-- The prepaid edit computes a read-only table of argument values once.
Later path checks receive the table, never the costly expressions. -/
private def stage (args : Scalar.Args) (vars : Scalar.Env) : Nat → Word :=
  let values := ((args.runWithin vars args.cost).getD ([],0)).1.toArray
  fun i => values[i]?.getD 0

private def unpack (args : Scalar.Args) (values : Nat → Word) : List Word :=
  (List.range (arity args)).map values

private theorem unpack_stage (args : Scalar.Args) (vars : Scalar.Env) :
    unpack args (stage args vars) = (args.run vars).1 := by
  simp only [unpack,stage,Scalar.Args.runWithin_spec,Scalar.limit,args.paid vars,ite_true,
    Option.getD_some]
  apply List.ext_getElem (by simp [arity_run])
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

private def prepay (k : Kind) (args : Scalar.Args) (vars : k.denote → Scalar.Env) :
    Code k (.pair k .writer) :=
  liftEdit (a := k) (b := .pair k .writer) {
    apply := fun x => (x,stage args (vars x))
    same := fun _ => rfl
    price := fun _ => args.cost
    mono := fun _ => Nat.le_refl _
    actual := fun _ => args.cost
    paid := fun _ => Nat.le_refl _
    formula := .lit args.cost
    agrees := fun _ => rfl
    flow := fun m => [.pair m .unknown]
    describes := fun _ _ _ ok => ⟨_, List.mem_singleton_self _, ok, trivial⟩
    preflight := some fun _ left => decide (args.cost ≤ left)
    preflight_ok := by
      intro test yes x n
      cases yes
      simp
  }

def arguments (xs : Fields) (key : String) (args : Scalar.Args) (b : Buffer) (v : Value xs) :=
  unpack args (stage args (Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length)))

theorem arguments_eq (xs : Fields) (key : String) (args : Scalar.Args) (b : Buffer) (v : Value xs) :
    arguments xs key args b v =
      (args.run (Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length))).1 :=
  unpack_stage _ _

def editBuffer (f : Loan.Func) (b : Buffer) (rs : List (List Word)) (args : List Word) :
    Word × Buffer :=
  let out := f.run b.data rs args
  (out.2, ⟨out.1, b.cap, (f.length ..).symm ▸ b.fits⟩)

theorem editBuffer_readOnly (f : Loan.Func) (h : f.readOnly = true) (b : Buffer)
    (rs : List (List Word)) (args : List Word) : (editBuffer f b rs args).2 = b := by
  have saved := f.readOnly_run (f.effect h) b.data rs args
  cases b
  simp only [editBuffer] at *
  congr 1

/-- Every reader is a projection from the same entry context. Aliases
therefore contribute once to a maximum, even with a pending sibling. -/
private def readerLimit (n : Nat) (m : Fact.Mark) : List (Reader xs) → Nat
  | [] => 0
  | r :: rs => max (LocalPrice.limit (r.lengthMark m) n) (readerLimit n m rs)

private theorem readerLimit_ok (rs : List (Reader xs)) (v : Value xs) {n : Nat}
    {root : Fact.Tree} {m : Fact.Mark} (size : (layout xs).measure.size v ≤ n)
    (h : Fact.Holds root m ((layout xs).measure.view v)) :
    ∀ bs ∈ inputs rs v, bs.length ≤ readerLimit n m rs := by
  induction rs with
  | nil => simp [inputs]
  | cons r rs ih =>
    intro bs mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_trans (LocalPrice.limit_ok (r.marked v root m h)
        (Nat.le_trans (r.bound v) size)) (Nat.le_max_left ..)
    · exact Nat.le_trans (ih _ rest) (Nat.le_max_right ..)

private def pricedEdit {a b : Kind} (e : Edit a b) (charge : Nat → Fact.Mark → Nat)
    (ok : ∀ x n root m, a.measure.size x ≤ n → Fact.Holds root m (a.measure.view x) →
      e.actual x ≤ charge n m) : Code a b :=
  { liftEdit e with localPrice := .edit e charge ok }

/-- A loan on just its target has no external reader projections. Its argument
table is prepaid once, outside the call, and a write preserves spare capacity. -/
private theorem scan_eq (f : Loan.Func) (xs : Fields) (key : String) (args : Scalar.Args)
    (b : Buffer) (v : Value xs) (s : Nat) :
    (Owner.Plan.scan f xs key args).eval (.pair (bufferSize.view b) ((layout xs).measure.view v)) s =
      let ws := arguments xs key args b v
      let out := editBuffer f b [] ws
      some (.pair (wordSize.view out.1) (.pair (bufferSize.view out.2) ((layout xs).measure.view v)),
        (Usage.tick args.cost).seq (Usage.tick (f.execute b.data [] ws).2.steps.peak).invoke) := by
  simp only [bufferSize, Owner.Plan.eval, owner_env, arguments_eq, editBuffer, wordSize,
    Buffer.spare, f.length]

def loan (f : Loan.Func) (xs : Fields) (key : String)
    (rs : List (Reader ((key,.buffer)::xs))) (args : Scalar.Args) :
    Code (.pair .buffer (layout xs)) (.pair .word (.pair .buffer (layout xs))) :=
  let op := Block.seq (prepay (.pair .buffer (layout xs)) args (fun (b,v) =>
      Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length)))
    (.call (pricedEdit (a := .pair (.pair .buffer (layout xs)) .writer)
    (b := .pair .word (.pair .buffer (layout xs))) {
      apply := fun ((b,v),table) =>
        let r := editBuffer f b (inputs rs (b,v)) (unpack args table)
        (r.1,r.2,v)
      same := by
        rintro ⟨⟨b,v⟩,table⟩
        simp [Kind.measure, Account.totals, pair, free, wordSize, editBuffer, bufferSize, Buffer.stock,
          Buffer.cells, Stock.ofSize, f.length]
      flow := fun m => [.pair .unknown (.pair
        (if f.readOnly then m.fst.fst else Transfer.overwrite m.fst.fst) m.fst.snd)]
      describes := by
        rintro ⟨⟨b,v⟩,table⟩ root m h
        refine ⟨_, List.mem_singleton_self _, trivial, ?_, h.fst.snd⟩
        split
        · rename_i yes
          change Fact.Holds root m.fst.fst (Kind.buffer.measure.view
            (editBuffer f b (inputs rs (b,v)) (unpack args table)).2)
          erw [editBuffer_readOnly f yes b (inputs rs (b,v)) (unpack args table)]
          exact h.fst.fst
        · exact Transfer.overwrite_ok (b := b)
            (out := (editBuffer f b (inputs rs (b,v)) (unpack args table)).2) h.fst.fst (f.length ..) rfl
      formula := f.quote.bill
      agrees := fun _ => rfl
      price := f.cost
      mono := f.mono
      actual := fun ((b,v),table) =>
        (f.execute b.data (inputs rs (b,v)) (unpack args table)).2.steps.peak
      preflight := some fun ((b,v),table) fuel =>
        f.fitsSteps b.data (inputs rs (b,v)) (unpack args table) fuel
      preflight_ok := by
        rintro test yes ⟨⟨b,v⟩,table⟩ fuel
        cases yes
        exact f.fitsSteps_iff _ _ _ _
      paid := by
        rintro ⟨⟨b,v⟩,table⟩
        refine Nat.le_trans (f.sound b.data (inputs rs (b,v)) (unpack args table)).1.1
          (f.mono ?_)
        exact max_le _ _ _ (Nat.le_add_right _ _) (inputs_bound rs (b,v))
    } (fun n m => f.cost (max (LocalPrice.limit m.fst.fst.snd.size n) (readerLimit n m.fst rs)))
    (by
      rintro ⟨⟨b,v⟩,table⟩ n root m size h
      change b.data.length + (layout xs).measure.size v + 0 ≤ n at size
      refine Nat.le_trans (f.sound b.data (inputs rs (b,v)) (unpack args table)).1.1 (f.mono ?_)
      apply max_le
      · exact Nat.le_trans (LocalPrice.limit_ok h.fst.fst.snd.size (by omega)) (Nat.le_max_left ..)
      · intro bs mem
        exact Nat.le_trans (readerLimit_ok rs (b,v) (n := n)
          (by change b.data.length + (layout xs).measure.size v ≤ n; omega) h.fst bs mem)
          (Nat.le_max_right ..))))
  { op with owner? := if empty : rs.isEmpty then some ⟨.scan f xs key args, by
      obtain rfl := List.isEmpty_iff.mp empty
      rintro ⟨b,v⟩ s
      exact scan_eq f xs key args b v s⟩ else none }

abbrev Packet (xs : Fields) := Kind.pair .buffer (layout xs)
abbrev Ticket (xs : Fields) := Kind.pair .pending (layout xs)
abbrev Sized (xs : Fields) := Kind.pair (.pair .buffer .word) (layout xs)

section Width

variable {xs : Fields} (f : Stream.Func) (rs : List (Reader xs))

/-- With no readers the public width applies at zero. Otherwise that value
is usable only after proving it covers the public formula at every size.
Checking the value at one avoids expanding most nonconstant polynomials. -/
private def fixedWidth : Bool :=
  rs.isEmpty || (f.width 1 == f.width 0 && f.output.bill.fits (.lit (f.width 0)))

private theorem fixedWidth_le (ok : fixedWidth f rs = true) (v : Value xs) (args : List Word) :
    (f.run (inputs rs v) args).1.length ≤ f.width 0 := by
  simp only [fixedWidth, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with empty | fixed
  · obtain rfl := List.isEmpty_iff.mp empty
    exact f.bounded _ args 0 (by simp [inputs])
  · exact Nat.le_trans (f.bounded _ args _ (inputs_bound rs v))
      (Loan.Bound.fits_sound fixed.2 _)

/-- Tighten the reservation and the caller's local growth together. Only
the public width is available across stream implementation changes. -/
def streamLimit (limit : Nat) : Nat :=
  if fixedWidth f rs then min limit (f.width 0) else limit

theorem streamLimit_iff (v : Value xs) (args : List Word) (limit : Nat) :
    (f.run (inputs rs v) args).1.length ≤ streamLimit f rs limit ↔
      (f.run (inputs rs v) args).1.length ≤ limit := by
  unfold streamLimit
  split
  · rename_i ok
    have := fixedWidth_le f rs ok v args
    omega
  · rfl

/-- A nonexpanding stream with one reader inherits every upper bound on
that reader's length. Exact copies qualify even with a loose advertised
width. A filter may emit nothing, so no lower bounds are inherited. -/
private def readerWidth (m : Fact.Mark) : Fact.Mark :=
  match rs with
  | [r] =>
    if f.output.bill.fits .size || f.copy?.isSome then .atom (.lit 0) (Transfer.uppers (r.lengthMark m))
    else .unknown
  | _ => .unknown

private theorem readerWidth_ok (v : Value xs) (args : List Word)
    {root : Fact.Tree} {m : Fact.Mark} (h : Fact.Holds root m ((layout xs).measure.view v)) :
    Fact.Holds root (readerWidth f rs m) (.atom (f.run (inputs rs v) args).1.length) := by
  unfold readerWidth
  split
  · rename_i r
    split
    · rename_i fits
      have le : (f.run (inputs [r] v) args).1.length ≤ (r.read v).length := by
        rcases Bool.or_eq_true_iff.mp fits with bill | copy
        · exact Nat.le_trans (f.bounded _ args (r.read v).length (by simp [inputs]))
            (Loan.Bound.fits_sound bill _)
        · exact Nat.le_of_eq (congrArg List.length ((f.copy?.get copy).down (r.read v) args))
      exact ⟨Nat.zero_le _, fun t mem => Nat.le_trans le
        (Transfer.uppers_ok (r.marked v root m h) t mem)⟩
    · trivial
  · trivial

/-- The per-reader price gives a numerical ceiling when all lengths are
bounded. Keep all reader terms until both checks have run. The request
caps the list when clamping the width for storage in a pending owner. -/
def plannedWidth (m : Fact.Mark) : Fact.Mark :=
  let width := readerWidth f rs m
  match rs.mapM (fun r => Transfer.ceiling (r.lengthMark m)) with
  | none => width
  | some ns => .atom (.lit 0) (.lit (f.widthAt ns) :: Transfer.uppers width)

/-- Both the planner's word limit and the allocator's spare capacity
use this same test. Every comparison proved for the reader survives. -/
theorem plannedWidth_covered (r : Reader xs) (m : Fact.Mark) {bound : Fact.Amount}
    (shrinks : (f.output.bill.fits .size || f.copy?.isSome) = true)
    (ok : Transfer.covered (r.lengthMark m) bound = true) :
    Transfer.covered (plannedWidth f [r] m) bound = true := by
  have eq : readerWidth f [r] m = .atom (.lit 0) (Transfer.uppers (r.lengthMark m)) := by
    simp only [readerWidth,ite_eq_left shrinks]
  unfold plannedWidth
  rw [eq]
  dsimp only
  split <;> simp only [Transfer.covered,Transfer.uppers,List.any_cons,Bool.or_eq_true]
  · exact ok
  · exact Or.inr ok

/-- The uniform and per-reader prices are both monotone in the lengths
of the same ordered list of readers. Repeated projections keep both slots. -/
private theorem amount_le (bill : Loan.Bound) (detail : Option Stream.Rates)
    (v : Value xs) (upper : Reader xs → Option Nat) {ns : List Nat}
    (covers : ∀ r k, upper r = some k → (r.read v).length ≤ k)
    (eq : rs.mapM upper = some ns) :
    Stream.amount bill detail ((inputs rs v).map List.length) ≤ Stream.amount bill detail ns := by
  have bounds : ((inputs rs v).map List.length).foldr max 0 ≤ ns.foldr max 0 ∧
      ∀ i : Nat, ((inputs rs v).map List.length)[i]?.getD 0 ≤ ns[i]?.getD 0 := by
    induction rs generalizing ns with
    | nil =>
      simp at eq
      subst ns
      exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
    | cons r rs ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at eq
      obtain ⟨_,head,_,tail,result⟩ := eq
      cases result
      have first := covers r _ head
      obtain ⟨rest,each⟩ := ih tail
      refine ⟨Nat.max_le.mpr ⟨Nat.le_trans first (Nat.le_max_left ..),
        Nat.le_trans rest (Nat.le_max_right ..)⟩, ?_⟩
      intro i
      cases i with
      | zero => exact first
      | succ j => exact each j
  cases detail with
  | none => exact Loan.Bound.mono _ bounds.1
  | some rates => exact Stream.Rates.eval_mono rates bounds.2

private theorem plannedWidth_ok (v : Value xs) (args : List Word)
    {root : Fact.Tree} {m : Fact.Mark} (h : Fact.Holds root m ((layout xs).measure.view v)) :
    Fact.Holds root (plannedWidth f rs m) (.atom (f.run (inputs rs v) args).1.length) := by
  have width := readerWidth_ok f rs v args h
  unfold plannedWidth
  dsimp only
  split
  · exact width
  · rename_i ns eq
    refine ⟨Nat.zero_le _, fun t mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | old
    · simp only [Stream.Func.run, Stream.Frame.output, List.length_reverse, Stream.Sink.length_eq]
      exact Nat.le_trans (f.pass _ args).1.sink.bounded (Nat.le_trans (f.pass_priced _ args).2
        (amount_le rs _ _ v _ (fun r _ => Transfer.ceiling_ok (r.marked v root m h)) eq))
    · exact Transfer.uppers_ok width t old

/-- The total size is always available to the step quote as a fallback. -/
private def streamCost (n : Nat) (m : Fact.Mark) :=
  f.costAt (rs.map fun r => LocalPrice.limit (r.lengthMark m) n)

private theorem streamCost_ok (v : Value xs) (args : List Word) {n : Nat}
    {root : Fact.Tree} {m : Fact.Mark} (size : (layout xs).measure.size v ≤ n)
    (h : Fact.Holds root m ((layout xs).measure.view v)) :
    (f.pass (inputs rs v) args).2.steps.peak ≤ streamCost f rs n m := by
  apply Nat.le_trans (f.pass_priced _ args).1.1.1
  apply amount_le rs _ _ v (fun r => some (LocalPrice.limit (r.lengthMark m) n))
  · intro r k eq
    cases eq
    exact LocalPrice.limit_ok (r.marked v root m h) (Nat.le_trans (r.bound v) size)
  · induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.mapM_cons, List.map_cons, ih]; rfl

end Width

/-- A plan over the explicit output limit takes the failure arm without
making any edits. In range the conversion to 32 bits is exact. -/
def plan (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) (limit : Nat) : Code (Packet xs) (.sum (Sized xs) (Packet xs)) :=
  let always := fixedWidth f rs && decide (f.width 0 ≤ limit ∧ f.width 0 < 2^32)
  .seq (prepay (Packet xs) args (fun (b,v) =>
      Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 b.data.length)))
    (pricedEdit (a := .pair (Packet xs) .writer) (b := .sum (Sized xs) (Packet xs)) {
    apply := fun ((b,v),table) =>
      let n := (f.run (inputs rs v) (unpack args table)).1.length
      if n ≤ limit ∧ n < 2^32 then .inl ((b,BitVec.ofNat 32 n),v) else .inr (b,v)
    same := by
      rintro ⟨⟨b,v⟩,table⟩
      by_cases h : (f.run (inputs rs v) (unpack args table)).1.length ≤ limit ∧
          (f.run (inputs rs v) (unpack args table)).1.length < 2^32
      all_goals simp [h, Packet, Sized, Kind.measure, Account.totals, pair, free, wordSize, sum] <;> repeat' constructor
    flow := fun m =>
      let width := plannedWidth f rs m.fst.snd
      .inl (.pair (.pair m.fst.fst width) m.fst.snd) ::
        if always || Transfer.covered width (.lit (min limit (2^32 - 1))) then [] else [.inr m.fst]
    describes := by
      rintro ⟨⟨b,v⟩,table⟩ root m h
      dsimp only
      by_cases fits : (f.run (inputs rs v) (unpack args table)).1.length ≤ limit ∧
          (f.run (inputs rs v) (unpack args table)).1.length < 2^32
      · erw [ite_eq_left fits]
        refine ⟨_, List.mem_cons_self, ⟨h.fst.fst, ?_⟩, h.fst.snd⟩
        change Fact.Holds _ _ (.atom (BitVec.ofNat 32
          (f.run (inputs rs v) (unpack args table)).1.length).toNat)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits.2]
        exact plannedWidth_ok f rs v (unpack args table) h.fst.snd
      · erw [ite_eq_right fits]
        have no : (always || Transfer.covered (plannedWidth f rs m.fst.snd)
            (.lit (min limit (2^32 - 1)))) = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          rcases Bool.or_eq_true_iff.mp yes with fixed | localWidth
          · simp only [always, Bool.and_eq_true, decide_eq_true_eq] at fixed
            have le := fixedWidth_le f rs fixed.1 v (unpack args table)
            exact fits ⟨Nat.le_trans le fixed.2.1, Nat.lt_of_le_of_lt le fixed.2.2⟩
          · have le := Transfer.covered_ok (plannedWidth_ok f rs v (unpack args table)
              h.fst.snd) localWidth
            rw [Fact.Amount.eval_lit] at le
            exact fits (by omega)
        exact ⟨.inr m.fst, by simp [no], h.fst⟩
    formula := f.work.bill
    agrees := fun _ => rfl
    price := f.cost
    mono := f.mono
    actual := fun ((b,v),table) =>
      (f.pass (inputs rs v) (unpack args table)).2.steps.peak
    preflight := some fun ((_,v),table) fuel =>
      f.fitsSteps (inputs rs v) (unpack args table) fuel
    preflight_ok := by
      rintro test yes ⟨⟨_,v⟩,table⟩ fuel
      cases yes
      exact f.fitsSteps_iff _ _ _
    paid := by
      rintro ⟨⟨b,v⟩,table⟩
      exact (f.work_bounded _ _ _ (fun bs h => Nat.le_trans (inputs_bound rs v bs h)
        (Nat.le_add_left _ _))).1.1
  } (fun n m => streamCost f rs n m.fst.snd) (by
    rintro ⟨⟨b,v⟩,table⟩ n root m size h
    change bufferSize.size b + (layout xs).measure.size v + 0 ≤ n at size
    exact streamCost_ok f rs v (unpack args table) (by omega) h.fst.snd))

def commit (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) : Code (Ticket xs) (.pair .word (Packet xs)) :=
  .seq (prepay (Ticket xs) args (fun (p,v) =>
      Scalar.put (env xs v) s!"len({key})" (BitVec.ofNat 32 p.buf.data.length)))
    (.seq (pricedEdit (a := .pair (Ticket xs) .writer)
    (b := .pair .word (.pair (.pair .pending .writer) (layout xs))) {
    apply := fun ((p,v),table) =>
      let r := f.run (inputs rs v) (unpack args table)
      let a := r.1.toArray
      (r.2, (p,fun i => a[i]?.getD 0), v)
    same := by
      rintro ⟨⟨p,v⟩,table⟩
      simp [Ticket, Kind.measure, Account.totals, pair, free, wordSize]
    flow := fun m => [.pair .unknown (.pair (.pair m.fst.fst .unknown) m.fst.snd)]
    describes := by
      rintro ⟨⟨p,v⟩,table⟩ root m h
      exact ⟨_, List.mem_singleton_self _, trivial, ⟨h.fst.fst, trivial⟩, h.fst.snd⟩
    formula := f.work.bill
    agrees := fun _ => rfl
    price := f.cost
    mono := f.mono
    actual := fun ((p,v),table) =>
      (f.pass (inputs rs v) (unpack args table)).2.steps.peak
    preflight := some fun ((_,v),table) fuel =>
      f.fitsSteps (inputs rs v) (unpack args table) fuel
    preflight_ok := by
      rintro test yes ⟨⟨_,v⟩,table⟩ fuel
      cases yes
      exact f.fitsSteps_iff _ _ _
    paid := by
      rintro ⟨⟨p,v⟩,table⟩
      exact (f.work_bounded _ _ _ (fun bs h => Nat.le_trans (inputs_bound rs v bs h)
        (Nat.le_add_left _ _))).1.1
  } (fun n m => streamCost f rs n m.fst.snd) (by
    rintro ⟨⟨p,v⟩,table⟩ n root m size h
    change pendingSize.size p + (layout xs).measure.size v + 0 ≤ n at size
    exact streamCost_ok f rs v (unpack args table) (by omega) h.fst.snd)) (.second (.first (.prim .write))))

private def rawStream (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) (limit : Nat) :
    Code (Packet xs) (.sum (.pair .word (Packet xs)) (Packet xs)) :=
  Block.call (.seq (plan f xs key rs args limit)
    (.branch (.seq (.first (.prim (.request limit))) (.seq .dist
      (.branch (.seq (commit f xs key rs args) .inl) .inr))) .inr))

private theorem produced (f : Stream.Func) (xs : Fields) (key : String) (r : Reader xs)
    (args : Scalar.Args) (limit : Nat) (b : Buffer) (v : Value xs) (space : Nat)
    (providers : Providers) :
    let ws := arguments xs key args b v
    let out := f.run [r.read v] ws
    let work := args.cost + (f.pass [r.read v] ws).2.steps.peak
    let result := ((rawStream f xs key [r] args limit).link providers).run sem (b,v) space
    Owner.Plan.produce b.data b.spare ((layout xs).measure.view v) out limit (.tick work) space =
      ((Kind.sum (.pair .word (Packet xs)) (Packet xs)).measure.view result.1, result.2) := by
  refine Owner.Plan.produce_eq (layout xs).measure b v _ _ _ space
    (plan f xs key [r] args limit).code (commit f xs key [r] args).code ?_ ?_
  · rw [← Usage.tick_seq]
    rfl
  · intro p saved s
    let ws := arguments xs key args p.buf v
    let out := f.run [r.read v] ws
    let work := (f.pass [r.read v] ws).2.steps.peak
    change ((out.2, write p (fun j => out.1.toArray[j]?.getD 0), v),
      (Usage.tick args.cost).seq ((Usage.tick work).seq .zero)) = _
    simp only [Usage.seq_zero (Usage.valid_tick _), Usage.tick_seq, out, work, ws, arguments, saved]

section Copy
open Fact

/-- Project the resolved reader position through the same products as
`Owner.Plan.read`. A missing field supplies no contents fact. -/
private def readerOrigin : Nat → Mark → Option Sequence
  | 0, m => match m with
    | .pair (.pair _ (.words _ s)) _ => s
    | _ => none
  | k+1, m => match m with
    | .pair _ tail => readerOrigin k tail
    | _ => none

private theorem readerOrigin_ok {root t : Tree} {m : Mark} (h : Holds root m t) (pos : Nat) :
    Tracks root (readerOrigin pos m) (Owner.Plan.read pos t) := by
  induction pos generalizing t m with
  | zero =>
    unfold readerOrigin
    split
    · cases t <;> try contradiction
      rename_i x y
      cases x <;> try exact False.elim h.1
      rename_i a b
      cases b <;> try exact False.elim h.1.2
      exact h.1.2.2
    · exact untracked _ _
  | succ k ih =>
    unfold readerOrigin
    split
    · cases t <;> try contradiction
      exact ih h.2
    · exact untracked _ _

/-- Keep the existing reservation and length facts. The copy proof
strengthens only the successful destination's initialized words. -/
private def recordCopy (s : Option Sequence) : Mark → Mark
  | .inl (.pair flag (.pair (.pair spare (.words len _)) rest)) =>
    .inl (.pair flag (.pair (.pair spare (.words len s)) rest))
  | m => m

private theorem recordCopy_ok {root rest : Tree} {m : Mark} {s : Option Sequence}
    {target : List Word} {spare limit space : Nat} {out : List Word × Word} {pass : Usage}
    (tracked : Tracks root s (target ++ out.1))
    (h : Holds root m (Owner.Plan.produce target spare rest out limit pass space).1) :
    Holds root (recordCopy s m) (Owner.Plan.produce target spare rest out limit pass space).1 := by
  rw [recordCopy.eq_def]
  split
  · simp only [Owner.Plan.produce] at h ⊢
    split <;> (try split) <;> (try split) <;>
      simp_all only [ite_true,ite_false,Holds,and_true]
  · exact h

private def streamSummary {xs : Fields} (f : Stream.Func) (rs : List (Reader xs))
    (summary : Analysis) (n : Nat) (m : Mark) : List Mark :=
  match rs, f.copy? with
  | [r], some _ =>
    let s := Sequence.join m.fst.snd.origin (readerOrigin r.pos m.snd)
    (summary n m).map (recordCopy s)
  | _, _ => summary n m

end Copy

def stream (f : Stream.Func) (xs : Fields) (key : String) (rs : List (Reader xs))
    (args : Scalar.Args) (limit : Nat) :
    Code (Packet xs) (.sum (.pair .word (Packet xs)) (Packet xs)) :=
  let op := rawStream f xs key rs args limit
  { op with
    summarize := streamSummary f rs op.summarize
    covers := by
      rintro env n ⟨(b : Buffer),v⟩ space root m h
      obtain ⟨o,mem,ok⟩ := op.covers env n (b,v) space root m h
      simp only [op,streamSummary] at mem ok ⊢
      split
      · rename_i r copy check
        refine ⟨_,List.mem_map_of_mem mem,?_⟩
        have run := congrArg Prod.fst (produced f xs key r args limit b v space env)
        dsimp only at run
        rw [← run] at ok ⊢
        apply recordCopy_ok _ ok
        rw [copy.down,← r.exposes]
        exact h.fst.snd.origin.join (readerOrigin_ok h.snd _)
      · exact ⟨o,mem,ok⟩
    owner? := match h : rs with
      | [r] => some ⟨.stream f xs key r.pos args limit, by
        subst rs
        rintro ⟨(b : Buffer),v⟩ space
        change (Owner.Plan.stream f xs key r.pos args limit).eval
          (.pair (.pair (.atom b.spare) (.words b.data)) ((layout xs).measure.view v)) space = _
        simp only [Owner.Plan.eval, owner_env, r.exposes, ← arguments_eq, Usage.tick_seq]
        exact congrArg some (produced f xs key r args limit b v space .original)⟩
      | _ => none }

end Lorenz.Named
