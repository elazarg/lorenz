import Lorenz.Trace

/-! Aggregate spending by resource name. Preserve the difference between
an unused grant and a name absent from the program. -/
namespace Lorenz.Store

abbrev Spending := List (String × Nat)

/-- The same inclusive interval describes a request and an inferred
bound. A single amount is the interval with equal endpoints. -/
structure SpendRange where
  least : Nat
  most : Nat
  deriving DecidableEq, Repr

abbrev SpendingGoals := List (String × SpendRange)

namespace SpendRange

def exact (n : Nat) : SpendRange := ⟨n,n⟩

def between (lo hi : Nat) : Except String SpendRange :=
  if lo ≤ hi then .ok ⟨lo,hi⟩ else .error s!"empty spending range {lo}..{hi}"

instance : ToString SpendRange :=
  ⟨fun r => if r.least == r.most then toString r.least else s!"{r.least}..{r.most}"⟩

def Contains (r : SpendRange) (n : Nat) := r.least ≤ n ∧ n ≤ r.most

theorem exact_iff (m n : Nat) : (exact m).Contains n ↔ n = m :=
  ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => h ▸ ⟨Nat.le_refl _,Nat.le_refl _⟩⟩

/-- Absence fails even a goal that includes zero. -/
def accepts (r : SpendRange) : Option Nat → Bool
  | none => false
  | some n => decide (r.least ≤ n ∧ n ≤ r.most)

theorem accepts_iff {r : SpendRange} {actual : Option Nat} :
    r.accepts actual = true ↔ ∃ n, actual = some n ∧ r.Contains n := by
  cases actual <;> simp [accepts,Contains]

def covers (r inner : SpendRange) : Bool :=
  decide (r.least ≤ inner.least ∧ inner.most ≤ r.most)

theorem contains_of_covers {r inner : SpendRange} {n : Nat}
    (ok : r.covers inner = true) (holds : inner.Contains n) : r.Contains n :=
  let ⟨lo,hi⟩ := of_decide_eq_true ok
  ⟨Nat.le_trans lo holds.1,Nat.le_trans holds.2 hi⟩

end SpendRange

def Event.charge? : Event → Option (String × Nat)
  | .quota t (.grant _) => some (t,0)
  | .quota t (.spend n) => some (t,n)
  | _ => none

namespace Ledger

def grant : Movement → Nat
  | .grant n => n
  | _ => 0

def spend : Movement → Nat
  | .spend n => n
  | _ => 0

def returned : Movement → Nat
  | .settle n => n
  | _ => 0

def units (f : Movement → Nat) (tag : String) : Event → Nat
  | .quota t m => if t = tag then f m else 0
  | _ => 0

def total (f : Movement → Nat) (tag : String) (es : List Event) : Nat :=
  (es.map (units f tag)).sum

@[simp] theorem empty (f : Movement → Nat) (tag : String) : total f tag [] = 0 := rfl

@[simp] theorem cons (f : Movement → Nat) (tag : String) (e : Event) (es : List Event) :
    total f tag (e :: es) = units f tag e + total f tag es := by simp [total]

@[simp] theorem append (f : Movement → Nat) (tag : String) (xs ys : List Event) :
    total f tag (xs ++ ys) = total f tag xs + total f tag ys := by simp [total]

/-- Sorted insertion makes the report independent of the order of grants
and the subdivision of a payment. The source admits at most 64 names. -/
def add (entry : String × Nat) : Spending → Spending
  | [] => [entry]
  | (t,n) :: xs =>
    if entry.1 = t then (t,n+entry.2) :: xs
    else if entry.1 < t then entry :: (t,n) :: xs
    else (t,n) :: add entry xs

def report (es : List Event) : Spending :=
  (es.filterMap Event.charge?).foldl (fun xs p => add p xs) []

private theorem names_add (tag : String) (p : String × Nat) (xs : Spending) :
    tag ∈ (add p xs).map Prod.fst ↔ tag = p.1 ∨ tag ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [add]
  | cons head xs ih =>
    obtain ⟨k,n⟩ := head
    simp only [add]
    split
    · subst k
      simp
    · split
      · simp
      · simp [ih,or_left_comm]

private def Ordered (xs : Spending) : Prop :=
  (xs.map Prod.fst).Pairwise (· < ·)

private theorem earlier {first t : String} {xs : Spending} {n : Nat}
    (sorted : Ordered ((first,n)::xs)) (lt : t < first) :
    List.lookup t ((first,n)::xs) = none := by
  have rest := (List.pairwise_cons.mp sorted).1
  apply List.lookup_eq_none_iff.mpr
  intro p mem
  apply bne_iff_ne.mpr
  rcases List.mem_cons.mp mem with rfl | tail
  · exact Std.ne_of_lt lt
  · exact Std.ne_of_lt (Std.lt_trans lt (rest _ (List.mem_map_of_mem tail)))

private theorem ordered_add (p : String × Nat) (xs : Spending) (sorted : Ordered xs) :
    Ordered (add p xs) := by
  induction xs with
  | nil => simp [Ordered,add]
  | cons x xs ih =>
    obtain ⟨t,n⟩ := x
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
    simp only [add]
    split
    · subst t; exact sorted
    · rename_i ne
      split
      · rename_i lt
        refine List.pairwise_cons.mpr ⟨?_,sorted⟩
        intro key mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact lt
        · exact Std.lt_trans lt (before _ rest)
      · rename_i lt
        have gt := ((Std.lt_trichotomy p.1 t).resolve_left lt).resolve_left ne
        refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro key mem
        rcases (names_add key p xs).mp mem with rfl | rest
        · exact gt
        · exact before _ rest

private theorem ordered_report (es : List Event) : Ordered (report es) := by
  suffices ∀ charges xs : Spending, Ordered xs →
      Ordered (charges.foldl (fun acc p => add p acc) xs) from
    this _ [] (by simp [Ordered])
  intro charges
  induction charges with
  | nil => exact fun _ h => h
  | cons p _ ih => exact fun xs h => ih _ (ordered_add p xs h)

private theorem ordered_ext {xs ys : Spending} (left : Ordered xs) (right : Ordered ys)
    (lookup : ∀ tag, xs.lookup tag = ys.lookup tag) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons p _ => obtain ⟨t,_⟩ := p; simpa using lookup t
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    cases ys with
    | nil => simpa using lookup a
    | cons y ys =>
      obtain ⟨b,m⟩ := y
      have same : a = b := by
        rcases Std.lt_trichotomy a b with lt | eq | gt
        · have bad := lookup a
          rw [List.lookup_cons_self, earlier right lt] at bad
          contradiction
        · exact eq
        · have bad := lookup b
          rw [earlier left gt,List.lookup_cons_self] at bad
          contradiction
      subst b
      have amounts := lookup a
      simp only [List.lookup_cons_self, Option.some.injEq] at amounts
      subst m
      obtain ⟨lfirst,ltail⟩ := List.pairwise_cons.mp left
      obtain ⟨rfirst,rtail⟩ := List.pairwise_cons.mp right
      apply congrArg ((a,n) :: ·)
      apply ih ltail rtail
      intro key
      by_cases eq : key = a
      · subst key
        have miss (zs : Spending) (h : ∀ t ∈ zs.map Prod.fst, a < t) : zs.lookup a = none :=
          List.lookup_eq_none_iff.mpr fun _ mem =>
            bne_iff_ne.mpr (Std.ne_of_lt (h _ (List.mem_map_of_mem mem)))
        exact (miss xs lfirst).trans (miss ys rfirst).symm
      · simpa only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using lookup key

/-- Reports are canonical. Equality depends only on the optional total
for each name, including the distinction between absence and zero. -/
theorem report_eq (a b : List Event) :
    report a = report b ↔ ∀ tag, (report a).lookup tag = (report b).lookup tag :=
  ⟨fun eq tag => congrArg (List.lookup tag) eq,ordered_ext (ordered_report a) (ordered_report b)⟩

private theorem names_fold (tag : String) (charges xs : Spending) :
    tag ∈ (charges.foldl (fun acc p => add p acc) xs).map Prod.fst ↔
      tag ∈ charges.map Prod.fst ∨ tag ∈ xs.map Prod.fst := by
  induction charges generalizing xs with
  | nil => simp
  | cons head charges ih =>
    simp only [List.foldl_cons, ih, names_add, List.map_cons, List.mem_cons]
    exact or_left_comm.trans or_assoc.symm

theorem report_none (tag : String) (es : List Event) :
    (report es).lookup tag = none ↔
      tag ∉ (es.filterMap Event.charge?).map Prod.fst := by
  have keys : (report es).lookup tag = none ↔ tag ∉ (report es).map Prod.fst := by
    rw [List.lookup_eq_none_iff]
    constructor
    · intro absent listed
      obtain ⟨p,mem,eq⟩ := List.mem_map.mp listed
      exact (bne_iff_ne.mp (absent p mem)) eq.symm
    · intro none p mem
      exact bne_iff_ne.mpr fun eq => none (List.mem_map.mpr ⟨p,mem,eq.symm⟩)
  rw [keys,report,names_fold]
  simp

private theorem lookup_cons (tag t : String) (n : Nat) (xs : Spending) :
    (List.lookup tag ((t,n) :: xs)).getD 0 = if t = tag then n else (xs.lookup tag).getD 0 := by
  by_cases h : tag = t
  · simp [List.lookup,h]
  · simp [List.lookup,beq_eq_false_iff_ne.mpr h,Ne.symm h]

private theorem lookup_add (tag : String) (p : String × Nat) (xs : Spending) (sorted : Ordered xs) :
    ((add p xs).lookup tag).getD 0 =
      (xs.lookup tag).getD 0 + if p.1 = tag then p.2 else 0 := by
  obtain ⟨k,m⟩ := p
  induction xs with
  | nil => simp [add,lookup_cons]
  | cons x xs ih =>
    obtain ⟨t,n⟩ := x
    simp only [add]
    split
    · subst t
      simp only [lookup_cons]
      split <;> simp_all
    · split
      · rename_i fresh
        by_cases same : k = tag
        · subst k
          rw [earlier sorted fresh]
          simp
        · simp [lookup_cons,same]
      · by_cases same : t = tag
        · subst t
          simp_all
        · simp [lookup_cons,same,ih (List.pairwise_cons.mp sorted).2]

private theorem fold_total (tag : String) (es : List Event) (xs : Spending) (sorted : Ordered xs) :
    (((es.filterMap Event.charge?).foldl (fun acc p => add p acc) xs).lookup tag).getD 0 =
      (xs.lookup tag).getD 0 + total spend tag es := by
  induction es generalizing xs with
  | nil => simp
  | cons e es ih =>
    have more (p : String × Nat) := ih _ (ordered_add p xs sorted)
    have next (p : String × Nat) := lookup_add tag p xs sorted
    cases e
    case quota t m =>
      cases m <;> simp [List.filterMap_cons,Event.charge?,ih xs sorted,more,next,units,spend,Nat.add_assoc]
    all_goals simp [List.filterMap_cons,Event.charge?,ih xs sorted,units]

/-- The executable table used in observations reports the actual sum
of the spend events, irrespective of interleaved storage operations. -/
theorem report_total (tag : String) (es : List Event) :
    ((report es).lookup tag).getD 0 = total spend tag es := by
  simpa [report,List.lookup] using fold_total tag es [] (by simp [Ordered])

end Ledger

def spending (p : Prog Op Unit Unit) (s : Nat) := Ledger.report (events p s)

end Lorenz.Store
