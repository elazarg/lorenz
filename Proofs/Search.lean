import Lorenz.Proof
import Lorenz.Loan.ReadOnly
import Lorenz.Footprint

/-!
# Binary search on unsigned words

The module checker selects the actual public functions in `lib/search.lorlib`.
Each bisection only needs a true prefix for the predicate being tested.
A position beyond the largest word saturates. A length below `2^32`
makes every position exact, including the endpoint after the last item.
-/

namespace Lorenz.Library.Search
open Loan Scalar

def source := include_str "../lib/search.lorlib"

structure Exports where
  bisectLeft : Func
  bisectRight : Func
  closedIntervalCount : Func
  containsKey : Func
  hasExactly : Func

/-- Select by name after checking the module and applying its export list. -/
def parsed : Option Exports := do
  let some p := Named.embeddedLibrary source | none
  let find (name : String) := p.lib.loans.find? (·.name == name)
  return ⟨← find "bisect_left", ← find "bisect_right", ← find "closed_interval_count",
    ← find "contains_key", ← find "has_exactly"⟩

def api := parsed.get (by decide +kernel)

private def query (right : Bool) : Query :=
  ⟨.target, "item", if right then .bin .ge (.var "key") (.var "item")
    else .bin .lt (.var "item") (.var "key"), "position"⟩

private def zero (dst : String) : Block := .act (.assign dst (.lit 0))

private def ret (value : Expr) : Block := .act (.ret (some value))

private def loan (key : String) (params : List String) (body : Block)
    (checked : body.indexOK [] = true) (readOnly : body.readOnly = true) : Func :=
  ⟨key, "sorted_words", [], params, true, body, checked, .exact _, true, fun _ => readOnly⟩

private def bisect (right : Bool) : Func :=
  loan (if right then "bisect_right" else "bisect_left") ["key"]
    (.seq (zero "position") (.seq (.partition (query right)) (ret (.var "position"))))
    rfl rfl

private def invoke (f : Func) (args : Args) (dst : String) : Block :=
  .inlineCall ⟨f.target, [], f.params, args, none, some dst, f.quote.bill⟩ f.body

private def pair (lo hi : String) (answer : Expr) : Block :=
  .seq (zero "left") (.seq (zero "right")
    (.seq (invoke (bisect false) (.cons (.var lo) .nil) "left")
      (.seq (invoke (bisect true) (.cons (.var hi) .nil) "right") (ret answer))))

private def interval : Func :=
  loan "closed_interval_count" ["lower","upper"]
    (pair "lower" "upper" (.select (.bin .le (.var "lower") (.var "upper"))
      (.bin .sub (.var "right") (.var "left")) (.lit 0))) rfl rfl

private def contains : Func :=
  loan "contains_key" ["key"] (pair "key" "key" (.bin .ne (.var "left") (.var "right"))) rfl rfl

private def exactly : Func :=
  loan "has_exactly" ["key","expected"]
    (.seq (zero "count") (.seq (invoke interval (.cons (.var "key") (.cons (.var "key") .nil)) "count")
      (ret (.bin .eq (.var "count") (.var "expected"))))) rfl rfl

/-- Kernel equality includes the bodies expanded at each call, public step
prices, read-only effects and argument order. -/
private theorem resolved :
    api = ⟨bisect false, bisect true, interval, contains, exactly⟩ := by kernel_rfl

theorem readOnly : api.bisectLeft.readOnly = true ∧ api.bisectRight.readOnly = true ∧
    api.closedIntervalCount.readOnly = true ∧ api.containsKey.readOnly = true ∧
    api.hasExactly.readOnly = true := by
  rw [resolved]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The predicate holds exactly at positions before `cut`. -/
def Prefix (xs : List Word) (p : Word → Bool) (cut : Nat) : Prop :=
  cut ≤ xs.length ∧ ∀ i (h : i < xs.length), p xs[i] = true ↔ i < cut

def LowerCut (xs : List Word) (key : Word) (cut : Nat) :=
  Prefix xs (fun x => decide (x.toNat < key.toNat)) cut

def UpperCut (xs : List Word) (key : Word) (cut : Nat) :=
  Prefix xs (fun x => decide (x.toNat ≤ key.toNat)) cut

/-- Report the endpoint after the last matching item, saturating at UINT32_MAX. -/
def position (cut : Nat) : Word := BitVec.ofNat 32 (min cut (2^32 - 1))

private def input (xs : List Word) : Vector Word xs.length := ⟨xs.toArray, List.size_toArray⟩

private def Runs {len : Nat} (b : Block) (s t : State len) : Prop :=
  ∀ k, ((b.compile len len).run sem s k).1 = t

private theorem Runs.seq {len : Nat} {s t u : State len} {x y : Block}
    (first : Runs x s t) (active : t.flow = .active) (second : Runs y t u) :
    Runs (.seq x y) s u := by
  intro k
  have step := first k
  unfold Block.compile at step
  simp only [Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem, step, active, beq_self_eq_true,
    ite_true, Sum.elim_inl]
  exact second _

private theorem Runs.zero {len : Nat} (s : State len) (dst : String) :
    Runs (zero dst) s (s.put dst 0) := fun _ => rfl

private theorem Runs.ret {len : Nat} (s : State len) (e : Expr) :
    Runs (ret e) s (s.act (.ret (some e))) := fun _ => rfl

/-- Parametric in free space, so the same proof works in a fresh call scope. -/
private def Returns (f : Func) (xs args : List Word) (w : Word) : Prop :=
  ∃ t, Runs f.body (f.initial xs [] args) t ∧ t.data = input xs ∧ t.result = w

variable {f : Func} {xs args : List Word} {w key : Word} {i j : Nat}

private theorem Returns.run (h : Returns f xs args w) :
    f.run xs [] args = (xs,w) := by
  obtain ⟨t,run,data,result⟩ := h
  simp [Func.run, (f.execute_refines xs [] args).1, Loan.limit, run 0, result, data, input]

private theorem Returns.call {actual : Args} (dst : String) (h : Returns f xs args w)
    (s : State xs.length) (span : s.span = xs.length) (data : s.data = input xs)
    (passed : (actual.run s.env).1 = args) :
    Runs (invoke f actual dst) s (s.put dst w) := by
  intro k
  obtain ⟨t,run,out,result⟩ := h
  let c : Call := ⟨f.target, [], f.params, actual, none, some dst, f.quote.bill⟩
  have enter : (s.enter c).1 = f.initial xs [] args := by
    simp [State.enter, c, span, data, input, passed, Func.initial]
  have same : t.data = s.data := out.trans data.symm
  have body := run ((Usage.tick (actual.cost + 1)).cells.remaining k)
  unfold Block.compile at body
  simp only [invoke, Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem]
  dsimp only [c] at enter
  rw [enter,body]
  simp only [State.leave, result, same]
  rfl

private theorem target {xs : List Word} (s : State xs.length)
    (span : s.span = xs.length) (data : s.data = input xs)
    (i : Nat) (h : i < xs.length) : s.read .target i = xs[i] := by
  simp [State.read, span, data, h, input, Vector.getD, Array.getD]

private theorem search (right : Bool) (shape : if right then UpperCut xs key i else LowerCut xs key i) :
    Returns (bisect right) xs [key] (position i) := by
  let start := (bisect right).initial xs [] [key]
  let s := start.put "position" 0
  let q := query right
  have width : s.size q.src = xs.length := rfl
  have param : s.env "key" = key := by
    simp [s, start, bisect, loan, Func.initial, Scope.start, State.put, State.env,
      Std.HashMap.getD_insert]
  have cut : i ≤ s.size q.src := by
    rw [width]
    split at shape <;> exact shape.1
  have valid (k : Nat) (h : k < s.size q.src) : s.accepts q k = true ↔ k < i := by
    have lt : k < xs.length := h
    have value := target s rfl rfl k lt
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at shape
    · rw [← shape.2 k lt]
      simp [q, query, State.accepts, Expr.eval, Expr.run, Bin.eval, flag, Scalar.put,
        value, param, BitVec.lt_def]
    · rw [← shape.2 k lt]
      simp [q, query, State.accepts, Expr.eval, Expr.run, Bin.eval, flag, Scalar.put,
        value, param, BitVec.le_def]
  have part : Runs (.partition q) s (s.report q i) :=
    fun k => Block.partition_spec q s k valid cut (Nat.le_of_eq width)
  refine ⟨_, (Runs.zero start "position").seq rfl
    (part.seq rfl (Runs.ret _ (.var "position"))), rfl, ?_⟩
  simp [State.result, State.act, Expr.eval, Expr.run, State.report, State.put, State.env,
    q, query, position]

/-- The left cut counts the prefix of unsigned words strictly below the key. -/
theorem bisect_left (h : LowerCut xs key i) :
    api.bisectLeft.run xs [] [key] = (xs,position i) := by
  rw [resolved]
  exact (search false h).run

/-- The right cut includes all words equal to the key. -/
theorem bisect_right (h : UpperCut xs key i) :
    api.bisectRight.run xs [] [key] = (xs,position i) := by
  rw [resolved]
  exact (search true h).run

theorem position_exact (small : i < 2^32) : (position i).toNat = i := by
  rw [position, Nat.min_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- Unsigned cuts are representable whenever the input length fits in a word. -/
theorem bisect_positions (fits : xs.length < 2^32)
    (left : LowerCut xs key i) (right : UpperCut xs key j) :
    (api.bisectLeft.run xs [] [key]).2.toNat = i ∧
    (api.bisectRight.run xs [] [key]).2.toNat = j := by
  rw [bisect_left left, bisect_right right]
  exact ⟨position_exact (Nat.lt_of_le_of_lt left.1 fits),
    position_exact (Nat.lt_of_le_of_lt right.1 fits)⟩

theorem Prefix.count {p : Word → Bool} (h : Prefix xs p i) : xs.countP p = i := by
  induction xs generalizing i with
  | nil =>
    have small := h.1
    simp at small
    rw [small]
    rfl
  | cons x xs ih =>
    have head : p x = true ↔ 0 < i := h.2 0 (by simp)
    have tail : Prefix xs p (i-1) := by
      have enough := h.1
      rw [List.length_cons] at enough
      refine ⟨by omega, ?_⟩
      intro k hk
      have here := h.2 (k+1) (by simpa using hk)
      rw [List.getElem_cons_succ] at here
      rw [here]
      omega
    simp only [List.countP_cons, ih tail, head]
    split <;> omega

def intervalCount (xs : List Word) (lo hi : Word) : Nat :=
  xs.countP (fun x => decide (lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat))

variable {lo hi : Word}

private theorem partition_count (left : LowerCut xs lo i) (right : UpperCut xs hi j)
    (ordered : lo.toNat ≤ hi.toNat) : i + intervalCount xs lo hi = j := by
  rw [← Prefix.count left, ← Prefix.count right, intervalCount]
  clear left right
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> split <;> omega

private theorem singleton_count (xs : List Word) (key : Word) :
    intervalCount xs key key = xs.count key := by
  rw [intervalCount, List.count_eq_countP]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq, BitVec.toNat_eq]
  omega

private theorem difference (fits : xs.length < 2^32)
    (left : LowerCut xs lo i) (right : UpperCut xs hi j) :
    (if lo ≤ hi then position j - position i else 0) = BitVec.ofNat 32 (intervalCount xs lo hi) := by
  split
  · rename_i ordered
    have sizes := partition_count left right (BitVec.le_def.mp ordered)
    have a := position_exact (Nat.lt_of_le_of_lt left.1 fits)
    have b := position_exact (Nat.lt_of_le_of_lt right.1 fits)
    have le : position i ≤ position j := BitVec.le_def.mpr (by omega)
    have small : intervalCount xs lo hi < 2^32 :=
      Nat.lt_of_le_of_lt List.countP_le_length fits
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le le, a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    omega
  · rename_i reversed
    rw [BitVec.le_def] at reversed
    have empty : intervalCount xs lo hi = 0 := by
      apply List.countP_eq_zero.mpr
      intro x _
      simp only [decide_eq_true_eq]
      omega
    rw [empty]
    rfl

private def ready (f : Func) (xs args : List Word) :=
  ((f.initial xs [] args).put "left" 0).put "right" 0

private theorem pair_result (p : Func) (params : List Word) (a b : String) (answer : Expr)
    (body : p.body = pair a b answer)
    (left : LowerCut xs lo i) (right : UpperCut xs hi j)
    (lower : (ready p xs params).env a = lo)
    (upper : ((ready p xs params).put "left" (position i)).env b = hi)
    (result : answer.eval ((((ready p xs params).put "left" (position i)).put "right"
      (position j)).env) = w) : Returns p xs params w := by
  let s := p.initial xs [] params
  let t := ready p xs params
  let u := t.put "left" (position i)
  have first := (search false left).call (actual := .cons (.var a) .nil) "left" t rfl rfl
    (by simp [Args.run, Expr.run, t, lower])
  have last := (search true right).call (actual := .cons (.var b) .nil) "right" u rfl rfl
    (by simp [Args.run, Expr.run, u, t, upper])
  have steps := (Runs.zero s "left").seq rfl ((Runs.zero _ "right").seq rfl
    (first.seq rfl (last.seq rfl (Runs.ret _ answer))))
  refine ⟨(u.put "right" (position j)).act (.ret (some answer)), ?_, rfl, result⟩
  rw [body]
  exact steps

private theorem interval_cut (left : LowerCut xs lo i) (right : UpperCut xs hi j) :
    Returns interval xs [lo,hi] (if lo ≤ hi then position j - position i else 0) := by
  apply pair_result _ _ "lower" "upper"
    (.select (.bin .le (.var "lower") (.var "upper"))
      (.bin .sub (.var "right") (.var "left")) (.lit 0)) rfl left right
  · simp [ready, interval, loan, Func.initial, Scope.start, State.env, State.put,
      Std.HashMap.getD_insert]
  · simp [ready, interval, loan, Func.initial, Scope.start, State.env, State.put,
      Std.HashMap.getD_insert]
  · by_cases order : lo ≤ hi <;>
      simp [ready, interval, loan, Func.initial, Scope.start, State.env, State.put,
        Std.HashMap.getD_insert, Expr.eval, Expr.run, Bin.eval, flag, order]

private theorem interval_result (fits : xs.length < 2^32)
    (left : LowerCut xs lo i) (right : UpperCut xs hi j) :
    Returns interval xs [lo,hi] (BitVec.ofNat 32 (intervalCount xs lo hi)) := by
  rw [← difference fits left right]
  exact interval_cut left right

/-- All occurrences of both endpoints count. A reversed interval gives zero. -/
theorem closed_interval_count (fits : xs.length < 2^32)
    (left : LowerCut xs lo i) (right : UpperCut xs hi j) :
    let out := api.closedIntervalCount.run xs [] [lo,hi]
    out.1 = xs ∧ out.2.toNat = intervalCount xs lo hi := by
  rw [resolved]
  change (interval.run xs [] [lo,hi]).1 = xs ∧ _
  rw [(interval_result fits left right).run]
  have small : intervalCount xs lo hi < 2^32 := Nat.lt_of_le_of_lt List.countP_le_length fits
  exact ⟨rfl, (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)⟩

/-- The two saturated positions can coincide on a very long input, even
when the key occurs beyond the representable positions. -/
theorem contains_cut (left : LowerCut xs key i) (right : UpperCut xs key j) :
    api.containsKey.run xs [] [key] = (xs, if position i = position j then 0 else 1) := by
  rw [resolved]
  apply Returns.run
  apply pair_result contains _ "key" "key" (.bin .ne (.var "left") (.var "right")) rfl left right
  · simp [ready, contains, loan, Func.initial, Scope.start, State.env, State.put,
      Std.HashMap.getD_insert]
  · simp [ready, contains, loan, Func.initial, Scope.start, State.env, State.put,
      Std.HashMap.getD_insert]
  · simp [Expr.eval, Expr.run, State.env, State.put, Std.HashMap.getD_insert, Bin.eval, flag]

theorem contains_key (fits : xs.length < 2^32)
    (left : LowerCut xs key i) (right : UpperCut xs key j) :
    api.containsKey.run xs [] [key] = (xs, if key ∈ xs then 1 else 0) := by
  have sizes := partition_count left right (Nat.le_refl _)
  rw [singleton_count] at sizes
  have equal : position i = position j ↔ key ∉ xs := by
    rw [BitVec.toNat_eq, position_exact (Nat.lt_of_le_of_lt left.1 fits),
      position_exact (Nat.lt_of_le_of_lt right.1 fits), ← List.count_eq_zero]
    omega
  rw [contains_cut left right]
  simp [equal]

theorem has_exactly (fits : xs.length < 2^32)
    (left : LowerCut xs key i) (right : UpperCut xs key j) (expected : Word) :
    api.hasExactly.run xs [] [key,expected] =
      (xs, if xs.count key = expected.toNat then 1 else 0) := by
  let start := exactly.initial xs [] [key,expected]
  let s := start.put "count" 0
  have count := interval_result fits left right
  rw [singleton_count] at count
  have sub := count.call (actual := .cons (.var "key") (.cons (.var "key") .nil))
    "count" s rfl rfl (by
      simp [Args.run, Expr.run, s, start, exactly, loan, Func.initial, Scope.start,
        State.env, State.put, Std.HashMap.getD_insert])
  have small : xs.count key < 2^32 := Nat.lt_of_le_of_lt List.count_le_length fits
  have equal : BitVec.ofNat 32 (xs.count key) = expected ↔ xs.count key = expected.toNat := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [resolved]
  apply Returns.run
  refine ⟨_, (Runs.zero start "count").seq rfl
    (sub.seq rfl (Runs.ret _ (.bin .eq (.var "count") (.var "expected")))), rfl, ?_⟩
  simp [s, start, exactly, loan, Func.initial, Scope.start, State.env, State.put,
    Std.HashMap.getD_insert, State.result, State.act, Expr.eval, Expr.run, Bin.eval, flag, equal]

/-- Unsigned sortedness suffices for every key. The prefix theorems above
also apply to inputs whose values are out of order within each side. -/
def Sorted (xs : List Word) := xs.Pairwise fun x y => x.toNat ≤ y.toNat

private theorem sorted_prefix {p : Word → Bool}
    (down : ∀ x y : Word, x.toNat ≤ y.toNat → p y = true → p x = true)
    (ordered : Sorted xs) : Prefix xs p (xs.countP p) := by
  refine ⟨List.countP_le_length, ?_⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨least,rest⟩ := List.pairwise_cons.mp ordered
    intro k hk
    by_cases head : p x = true
    · rw [List.countP_cons, ite_eq_left head]
      cases k with
      | zero => simp [head]
      | succ k =>
        rw [List.getElem_cons_succ, Nat.succ_lt_succ_iff]
        exact ih rest k (by simpa using hk)
    · have none : ∀ y ∈ x :: xs, ¬p y = true := by
        intro y mem yes
        rcases List.mem_cons.mp mem with rfl | below
        · exact head yes
        · exact head (down x y (least y below) yes)
      have failed := none _ (List.getElem_mem hk)
      rw [List.countP_eq_zero.mpr none]
      simp [failed]

def lowerRank (xs : List Word) (key : Word) := xs.countP (fun x => decide (x.toNat < key.toNat))
def upperRank (xs : List Word) (key : Word) := xs.countP (fun x => decide (x.toNat ≤ key.toNat))

theorem Sorted.lower (ordered : Sorted xs) (key : Word) : LowerCut xs key (lowerRank xs key) :=
  sorted_prefix (by simp only [decide_eq_true_eq]; intros; omega) ordered

theorem Sorted.upper (ordered : Sorted xs) (key : Word) : UpperCut xs key (upperRank xs key) :=
  sorted_prefix (by simp only [decide_eq_true_eq]; intros; omega) ordered

theorem sorted_positions (ordered : Sorted xs) (fits : xs.length < 2^32) (key : Word) :
    (api.bisectLeft.run xs [] [key]).2.toNat = lowerRank xs key ∧
    (api.bisectRight.run xs [] [key]).2.toNat = upperRank xs key :=
  bisect_positions fits (ordered.lower key) (ordered.upper key)

private theorem edit_result {f : Func} {b : Buffer} {key answer : Word}
    (run : f.run b.data [] [key] = (b.data, answer)) :
    Named.editBuffer f b [] [key] = (answer,b) := by
  simp [Named.editBuffer, run]

/-- Admission supplies the length bound for every array passed to an
edit in this pool. A membership query returns the original owner, with
its capacity intact. Sortedness is still a premise of the query. -/
theorem contains_in_pool {p : Static.Block Static.unitSize Static.unitSize}
    {budget : Budget} {r : Unit × Usage} (ok : p.code.admit Store.sem () budget = some r)
    (small : budget.cells ≤ 2^32) {b : Buffer} (seen : b ∈ Store.editBuffers p.code () budget.cells)
    (ordered : Sorted b.data) (key : Word) :
    Named.editBuffer api.containsKey b [] [key] = (if key ∈ b.data then 1 else 0, b) := by
  apply edit_result
  exact contains_key (p.admitted_edit_length ok small seen) (ordered.lower key) (ordered.upper key)

/-- Order and length constrain the meaning of an answer. Neither is
required to protect the caller's array. -/
theorem preserves (xs args : List Word) {f : Func}
    (member : f ∈ [api.bisectLeft, api.bisectRight, api.closedIntervalCount, api.containsKey,
      api.hasExactly]) : (f.run xs [] args).1 = xs := by
  apply f.readOnly_run
  apply f.effect
  apply List.all_eq_true.mp _ _ member
  rw [resolved]
  rfl

/-- Public step ceilings for the resolved functions, before caller dispatch. -/
theorem prices (n : Nat) :
    api.bisectLeft.cost n = 4 * bits n + 6 ∧
    api.bisectRight.cost n = 4 * bits n + 6 ∧
    api.closedIntervalCount.cost n = 8 * bits n + 29 ∧
    api.containsKey.cost n = 8 * bits n + 24 ∧
    api.hasExactly.cost n = 8 * bits n + 38 := by
  rw [resolved]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Lorenz.Library.Search
