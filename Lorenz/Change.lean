import Lorenz.Strength
import Lorenz.Core

/-!
# Per-visit bounds for unknown inputs

Check a projection with no facts about its neighbours. The proposed
change is inferred from ordinary visits. Two independent checks cover
every possible amount at that projection, on either side of saturation.
A debit and a credit give bounds on the change in one visit, even if
the branch taken depends on the rest of the state or on free storage.
-/
namespace Lorenz.Fact

namespace Change

/-- Project an amount or the initialized length of a word sequence. -/
inductive Field where
  | amount
  | length
  | under (side : Dir) (inner : Field)
  deriving Repr

def Field.put (m : Mark) : Field → Mark
  | .amount => m
  | .length => .words m none
  | .under .fst f => .pair (f.put m) .unknown
  | .under .snd f => .pair .unknown (f.put m)
  | .under .inl f => .inl (f.put m)
  | .under .inr f => .inr (f.put m)

def Field.read : Field → Tree → Option Nat
  | .amount, .atom x => some x
  | .length, .words xs => some xs.length
  | .under .fst f, .pair x _ | .under .snd f, .pair _ x => f.read x
  | .under .inl f, .inl x | .under .inr f, .inr x => f.read x
  | _, _ => none

theorem Field.bounds (f : Field) (root x : Tree) (a : Amount) (us : List Term) :
    Holds root (f.put (.atom a us)) x ↔
      ∃ n, f.read x = some n ∧ a.eval root ≤ n ∧ ∀ u ∈ us, n ≤ u.eval root := by
  induction f generalizing x with
  | amount | length => cases x <;> simp [put,read,Holds,Tracks,eq_comm]
  | under d f ih =>
    cases d <;> cases x <;> simp [put,read,Holds,ih]

structure Rate where
  field : Field
  debit : Nat
  credit : Nat
  upper : Bool
  deriving Repr

/-- On the high side write the balance as x + debit. On the low
side write it as x and also provide the literal ceiling debit - 1. -/
def Rate.before (r : Rate) (high : Bool) : Mark :=
  r.field.put (if high then .known (.ref [] 0 r.debit)
    else .atom (.ref []) [.ref [], .lit (r.debit-1)])

/-- The same algebra as an admission gate, applied to a *bound*.
An offset saturates below zero, even on an unfunded input. -/
structure Offset where
  take : Nat
  give : Nat
  deriving Repr

def Offset.apply (d : Offset) (x : Nat) := x - d.take + d.give

theorem Offset.mono (d : Offset) {x y : Nat} (le : x ≤ y) : d.apply x ≤ d.apply y := by
  simp only [apply]
  omega

def Offset.times (d : Offset) (n : Nat) : Offset :=
  let price := (Demand.ofGate d.take d.give).times n
  ⟨price.peak,price.remaining price.peak⟩

@[simp] theorem Offset.times_zero (d : Offset) (x : Nat) : (d.times 0).apply x = x := by
  simp [times,apply,Demand.times,Demand.zero,Demand.remaining]

theorem Offset.times_succ (d : Offset) (n x : Nat) :
    (d.times (n+1)).apply x = (d.times n).apply (d.apply x) := by
  have valid := (Demand.valid_ofGate d.take d.give).times n
  simp only [times,apply,Demand.times]
  generalize (Demand.ofGate d.take d.give).times n = p at *
  simp only [Demand.Valid,Demand.seq,Demand.ofGate,Demand.remaining] at *
  omega

structure Law where
  lo : Offset
  hi : Offset
  deriving Repr

/-- On the low side, a large enough subtraction always saturates. -/
def Offset.target (d : Offset) (cut : Nat) (high : Bool) : Term :=
  if !high && cut ≤ d.take then .lit d.give
  else (Term.ref [] 0 (if high then cut else 0)).shift d.take d.give

private def origin (cut n : Nat) : Tree := .atom (if cut ≤ n then n-cut else n)

private theorem Offset.target_eval (d : Offset) (cut n : Nat) :
    (d.target cut (decide (cut ≤ n))).eval (origin cut n) = d.apply n := by
  by_cases h : cut ≤ n
  · simp [target,origin,h]
    simp [Term.eval,Tree.get,h,Nat.sub_add_cancel,apply]
  · simp [target,origin,h]
    split
    · simp [Term.eval,apply]
      omega
    · rw [Term.eval_shift]
      simp [Term.eval,Tree.get,apply]

def Rate.after (r : Rate) (law : Law) (high : Bool) : Mark :=
  let lo := law.lo.target r.debit high
  let hi := law.hi.target r.debit high
  r.field.put (.atom lo.amount (if r.upper then [hi] else []))

def Rate.probes (r : Rate) (body : Flow) : List Mark × List Mark :=
  (body (r.before true),if r.debit = 0 then [] else body (r.before false))

def Rate.accepts (r : Rate) (outs : List Mark × List Mark) (law : Law) : Bool :=
  outs.1.all (·.entails (r.after law true)) && outs.2.all (·.entails (r.after law false))

theorem Rate.step {x y : Tree} {body : Flow} (ok : Describes body x y)
    {r : Rate} {law : Law} (checked : r.accepts (r.probes body) law = true)
    {n : Nat} (read : r.field.read x = some n) :
    ∃ k, r.field.read y = some k ∧ law.lo.apply n ≤ k ∧ (r.upper = true → k ≤ law.hi.apply n) := by
  have entry : Holds (origin r.debit n) (r.before (decide (r.debit ≤ n))) x := by
    by_cases h : r.debit ≤ n
    · simp only [h,decide_true,before,ite_true]
      apply (r.field.bounds ..).mpr
      exact ⟨n,read,by simp [origin,h,Term.amount,Term.eval,Tree.get,Nat.sub_add_cancel]⟩
    · simp only [h,decide_false,before,Bool.false_eq_true,ite_false]
      apply (r.field.bounds ..).mpr
      exact ⟨n,read,by simp [origin,h,Term.eval,Tree.get]; omega⟩
  obtain ⟨o,mem,valid⟩ := ok _ _ entry
  have accepted : o.entails (r.after law (decide (r.debit ≤ n))) = true := by
    obtain ⟨hi,lo⟩ := Bool.and_eq_true_iff.mp checked
    by_cases h : r.debit ≤ n
    · simp only [h,decide_true] at mem ⊢
      exact List.all_eq_true.mp hi o mem
    · simp only [h,decide_false] at mem ⊢
      simp only [probes,show r.debit ≠ 0 by omega,ite_false] at lo
      exact List.all_eq_true.mp lo o mem
  obtain ⟨k,found,l,u⟩ := (r.field.bounds ..).mp (valid.of_entails accepted)
  exact ⟨k,found,by simpa only [Term.eval_amount,Offset.target_eval] using l,
    fun upper => by simpa [upper,Offset.target_eval] using u⟩

theorem Rate.iter {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    {r : Rate} {law : Law} (checked : r.accepts (r.probes body) law = true)
    (count : Nat) (a : α) (s : Nat) {n : Nat} (read : r.field.read (view a) = some n) :
    ∃ k, r.field.read (view (Prog.iter step count a s).1) = some k ∧
      (law.lo.times count).apply n ≤ k ∧ (r.upper = true → k ≤ (law.hi.times count).apply n) := by
  induction count generalizing a s n with
  | zero => exact ⟨n,read,by simp⟩
  | succ count ih =>
    obtain ⟨j,seen,l,u⟩ := Rate.step (ok a s) checked read
    obtain ⟨k,found,l',u'⟩ := ih _ ((step a s).2.cells.remaining s) seen
    simp only [Offset.times_succ]
    exact ⟨k,found,Nat.le_trans (Offset.mono _ l) l',
      fun h => Nat.le_trans (u' h) (Offset.mono _ (u h))⟩

/-- The facts available before the whole loop. -/
structure Trial where
  rate : Rate
  lower : Amount
  uppers : List Term
  deriving Repr

def Trial.entry (t : Trial) := t.rate.field.put (.atom t.lower t.uppers)

/-- For a compulsory debit d the final amount on a shortage can
still be d - 1. For example, subtracting four whenever affordable
gives an upper bound of max(x - 4, 3) = x - 7 + 3. -/
def Rate.tight (r : Rate) : Law :=
  if r.debit = 0 then ⟨⟨0,r.credit⟩,⟨0,r.credit⟩⟩
  else ⟨⟨r.debit,0⟩,⟨r.debit+(r.debit-1),r.debit-1⟩⟩

def Rate.wide (r : Rate) : Law := ⟨⟨r.debit,0⟩,⟨0,r.credit⟩⟩

/-- Try two laws on the same pair of visits. -/
def Rate.check (r : Rate) (body : Flow) : Option Law :=
  let outs := r.probes body
  if r.accepts outs r.tight then some r.tight
  else if r.accepts outs r.wide then some r.wide else none

theorem Rate.accepted {r : Rate} {law : Law} {body : Flow}
    (passed : r.check body = some law) : r.accepts (r.probes body) law = true := by
  simp only [check] at passed
  split at passed
  · cases passed; assumption
  · split at passed
    · cases passed; assumption
    · contradiction

def Trial.result (t : Trial) (count : Nat) (law : Law) : Mark :=
  let lo := law.lo.times count
  let hi := law.hi.times count
  t.rate.field.put (.atom (t.lower.shift lo.take lo.give)
    (if t.rate.upper then t.uppers.map (·.shift hi.take hi.give) else []))

private theorem result_ok {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    {t : Trial} {law : Law} (checked : t.rate.check body = some law)
    (count : Nat) (a : α) (s : Nat) {root : Tree} (entry : Holds root t.entry (view a)) :
    Holds root (t.result count law) (view (Prog.iter step count a s).1) := by
  obtain ⟨n,read,lo,hi⟩ := (t.rate.field.bounds ..).mp entry
  obtain ⟨k,found,l,u⟩ := Rate.iter view step body ok (Rate.accepted checked) count a s read
  apply (t.rate.field.bounds ..).mpr
  refine ⟨k,found,?_,?_⟩
  · rw [Amount.eval_shift]
    exact Nat.le_trans ((law.lo.times count).mono lo) l
  · split
    · rename_i upper
      intro w mem
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      rw [Term.eval_shift]
      exact Nat.le_trans (u upper) ((law.hi.times count).mono (hi _ hv))
    · simp

/-- A change to the offset of an input reference suggests a rate.
Saturation and floors can make this guess wrong. Only `Rate.check`
is used to justify a bound. -/
private def hint (f : Field) (x : Amount) (us : List Term) (ys : List Mark) : List Trial := Id.run do
  let (p,k) :: _ := x.refs | return []
  let mut d := 0
  let mut g := 0
  let mut upper := !us.isEmpty
  for y in ys do
    let .atom other vs := y | continue
    if vs.isEmpty then upper := false
    let some j := other.refs.lookup p | continue
    d := max d (x.floor + j - (other.floor + k))
    g := max g (other.floor + k - (x.floor + j))
  if d == 0 && g == 0 then return []
  return [⟨⟨f,d,g,upper⟩,x,us⟩]

private def under (side : Dir) (ts : List Trial) :=
  ts.map fun t => { t with rate.field := .under side t.rate.field }

private def hints : Mark → List Mark → List Trial
  | .atom x us, ys => hint .amount x us ys
  | .words (.atom x us) _, ys => hint .length x us (ys.map Mark.size)
  | .pair x y, ys =>
    under .fst (hints x (ys.map Mark.fst)) ++ under .snd (hints y (ys.map Mark.snd))
  | .inl x, ys => under .inl (hints x (ys.filterMap fun | .inl y => some y | _ => none))
  | .inr x, ys => under .inr (hints x (ys.filterMap fun | .inr y => some y | _ => none))
  | _, _ => []

private def collect (body : Flow) (m : Mark) (count : Nat) : List Trial → Mark
  | [] => .unknown
  | t :: ts =>
    let more := collect body m count ts
    if m.entails t.entry then
      match t.rate.check body with
      | some law => (t.result count law).tighten more
      | none => more
    else more

private theorem collect_ok {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    (count : Nat) (a : α) (s : Nat) {m : Mark} {root : Tree} (start : Holds root m (view a))
    (ts : List Trial) :
    Holds root (collect body m count ts) (view (Prog.iter step count a s).1) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    simp only [collect]
    split
    · rename_i entailed
      split
      · rename_i law passed
        exact (result_ok view step body ok passed count a s (start.of_entails entailed)).tighten ih
      · exact ih
    · exact ih

private def affordable (cost fuel : Nat) (ts : List Trial) := ts.take (fuel / (2*cost))

/-- Reserve at least half the remaining allowance for other proofs. -/
private theorem affordable_bound (cost fuel : Nat) (ts : List Trial) :
    2 * ((affordable cost fuel ts).length * cost) ≤ fuel := by
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by simp only [affordable,List.length_take]; exact Nat.min_le_left _ _))
    (Nat.div_mul_le_self fuel (2*cost))

/-- Skip the probes on a deterministic visit when simple iteration
fits. One trial pays for both high and low, even if only one runs. -/
def infer (body : Flow) (weight fuel count : Nat) (ms next : List Mark) : Nat × Mark :=
  let cost := 8*weight
  match ms with
  | [m] =>
    if 2 < count ∧ 2*cost ≤ fuel ∧ (next.length ≠ 1 ∨ count * weight > fuel) then
      let ts := affordable cost fuel (hints m next)
      (fuel-ts.length*cost,collect body m count ts)
    else (fuel,.unknown)
  | _ => (fuel,.unknown)

theorem infer_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Flow) (ok : ∀ a s, Describes body (view a) (view (step a s).1))
    (weight fuel count : Nat) (a : α) (s : Nat)
    {root : Tree} {m : Mark} {ms : List Mark} (next : List Mark)
    (mem : m ∈ ms) (start : Holds root m (view a)) :
    Holds root (infer body weight fuel count ms next).2 (view (Prog.iter step count a s).1) := by
  simp only [infer]
  split <;> try trivial
  rw [List.mem_singleton] at mem
  subst m
  split
  · exact collect_ok view step body ok _ _ _ start _
  · trivial

end Change
end Lorenz.Fact
