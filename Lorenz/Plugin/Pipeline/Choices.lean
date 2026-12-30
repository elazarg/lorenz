import Lorenz.Plugin.Pipeline.Ceiling
import Lorenz.Plugin.Emit
import Lorenz.Wasm.Search

/-!
# Choosing implementations for a pipeline

Lower each eligible variant once per pass. Keep the complete product
for up to three passes. For longer pipelines, first collapse identical
bodies at each site. If the product is still large, sample a bounded
set of schedules. Generation and replay use the same schedules.

Only the eventual wrapper check can establish a bill. Local costs guide
this search, and a search miss says nothing about omitted schedules.
-/
namespace Lorenz.Plugin.Pipeline

private abbrev Result := Except String

private def variants (specialize baseline elide : Bool) (e : Entry) : List (Result (Plugin.Prepared e)) :=
  (Plugin.implementations baseline e.provider.body specialize (elide := elide)).map (· e)

/-- Keep the original order, including ties and which pass reports an
error first. There are at most five variants at any one site. -/
private def complete (specialize baseline elide : Bool) : (c : Pipeline) → List (Result (Lowered c))
  | .last e => (variants specialize baseline elide e).map (·.map Lowered.last)
  | .more e t =>
    let tail := complete specialize baseline elide t
    (variants specialize baseline elide e).flatMap fun a => tail.map fun b => do
      return .more (← a) (← b)

private def same {e} : Result (Plugin.Prepared e) → Result (Plugin.Prepared e) → Bool
  | .ok a, .ok b => a.plan.body == b.plan.body
  | .error a, .error b => a == b
  | _, _ => false

/-- Index each variant by its first occurrence. Keep all indices so
uniform schedules can still ask for the same transform at every site. -/
private structure Menu where
  indices : List Nat
  scores : List (Nat × Wasm.Bill)

/-- Price the body at its deployment limits and measure the emitted helper
prefix at its routed offsets. The terminal sequence is fixed at each site. -/
private def menu {e} (b : Buffers) (prior : Nat) (head : Option Nat)
    (xs : List (Result (Plugin.Prepared e))) : Menu :=
  let ids := xs.map fun a => xs.findIdx (same a)
  let scores := ids.eraseDups.filterMap fun i => do
    let .ok a ← xs[i]? | none
    let p := a.plan.atSite (.routed b.origin prior b.stride b.dest b.caps) a.plan.pages
    let cost := bodyCeiling p.body p.limit b.stride head none p.readers p.caps
    let bytes := (Emit.runBody p (Emit.prelude p)).size
    return (i,⟨cost,p.locals,p.pages,bytes⟩)
  ⟨ids,scores⟩

private structure Factored (c : Pipeline) where
  menus : List Menu
  build : List Nat → Result (Lowered c)

private def lookupVariant {e} (xs : List (Result (Plugin.Prepared e))) (ids : List Nat) :
    Result (Plugin.Prepared e) :=
  (ids.head?.bind fun i => xs[i]?).getD (.error "missing pipeline implementation")

private def factor (specialize elide : Bool) (b : Buffers) (prior : Nat) (head : Option Nat) : (c : Pipeline) → Factored c
  | .last e =>
    let xs := variants specialize false elide e
    ⟨[menu b prior head xs],fun ids => (lookupVariant xs ids).map Lowered.last⟩
  | .more e t =>
    let xs := variants specialize false elide e
    let next := prior + (e.provider.readers.length - 1)
    let rest := factor specialize elide b.next next (some e.maxWidth) t
    ⟨menu b prior head xs :: rest.menus, fun ids => do
      return .more (← lookupVariant xs ids) (← rest.build ids.tail)⟩

/-- Check the product size before constructing each layer. -/
private def product : List Menu → Option (List (List Nat))
  | [] => some [[]]
  | m :: ms => do
    let tail ← product ms
    let choices := m.indices.eraseDups
    guard (choices.length * tail.length ≤ 32)
    return choices.flatMap fun i => tail.map (i :: ·)

private def Menu.pick (m : Menu) (rank : Wasm.Bill → List Nat) : Nat :=
  match m.scores with
  | [] => 0
  | x :: xs => (xs.foldl (fun best p =>
      if (rank p.2).lex (rank best.2) then p else best) x).1

/-- The common variants are reference, optimized and predicated. A
missing loop variant falls back to the available loop optimization,
or to ordinary optimization on a pass with no eligible loop. -/
private def Menu.uniform (m : Menu) (i : Nat) : Nat :=
  m.indices[i]?.getD (m.indices[3]?.getD (m.indices[1]?.getD 0))

/-- Keep the reference first and try a working variant at every site
even if every uniform combination contains a failed lowering. Explore
both directions between fast and small code, plus intermediate prices
for saving a byte. At most 5 + 1 + 5 + 3*7 schedules survive. -/
private def sample (ms : List Menu) : List (List Nat) :=
  let uniform := (List.range 5).map fun i => ms.map (·.uniform i)
  let fallback := ms.map (·.pick (fun _ => []))
  let minimize := fun g => ms.map (·.pick (·.rank g))
  let fast := minimize .ops
  let small := minimize .bytes
  let goals := [fast,small,minimize .stack,minimize .control,minimize .locals]
  let mixed := (List.range 7).flatMap fun j =>
    let k := (j+1) * ms.length / 8
    let balanced := ms.map fun m => m.pick fun b => [b.ops + 4^j * b.bytes,b.ops,b.bytes]
    [fast.take k ++ small.drop k, small.take k ++ fast.drop k, balanced]
  (uniform ++ [fallback] ++ goals ++ mixed).eraseDups

def choices (c : Pipeline) (baseline : Bool) (specialize := true) (elide := true) :
    List (Except String (Lowered c)) :=
  if baseline || c.stages ≤ 3 then complete specialize baseline elide c else
    let f := factor specialize elide c.buffers 1 none c
    let schedules := match product f.menus with
      | some all => all
      | none => sample f.menus
    schedules.map f.build

private theorem complete_length (c : Pipeline) (specialize baseline elide : Bool) :
    (complete specialize baseline elide c).length ≤ (if baseline then 1 else 5)^c.stages := by
  have stage (e : Entry) : (variants specialize baseline elide e).length ≤ if baseline then 1 else 5 := by
    cases baseline
    · simp only [variants,List.length_map,Plugin.implementations,Bool.false_eq_true,ite_false]
      split <;> split <;> simp
    · exact Nat.le_refl _
  induction c with
  | last e =>
    rw [complete,List.length_map,stages,Nat.pow_one]
    exact stage e
  | more e t ih =>
    simp only [complete,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
      stages,Nat.pow_succ]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul ih (stage e)

private theorem product_length {ms : List Menu} {xs : List (List Nat)}
    (h : product ms = some xs) : xs.length ≤ 32 := by
  cases ms with
  | nil => cases h; decide
  | cons m ms =>
    simp only [product,bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at h
    obtain ⟨tail,_,_,ok,rfl⟩ := h
    split at ok <;> try contradiction
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
    assumption

private theorem distinct_length (xs : List (List Nat)) : xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (distinct_length _) (List.length_filter_le ..))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem sample_length (ms : List Menu) : (sample ms).length ≤ 32 := by
  unfold sample
  apply Nat.le_trans (distinct_length _)
  simp only [List.length_append,List.length_flatMap,List.length_map,List.length_range,
    List.length_cons,List.length_nil,List.map_const',List.sum_replicate_nat]
  decide

/-- The bound counts failed attempts as well as complete candidates. -/
theorem choices_bound (c : Pipeline) (baseline : Bool) (specialize := true) (elide := true) :
    (choices c baseline specialize elide).length ≤ if baseline then 1 else if c.stages ≤ 3 then 5^c.stages else 32 := by
  cases baseline with
  | true => simpa [choices] using complete_length c specialize true elide
  | false =>
    by_cases h : c.stages ≤ 3
    · simpa [choices,h] using complete_length c specialize false elide
    simp only [choices,Bool.false_or,decide_eq_true_eq,ite_eq_right h,Bool.false_eq_true,
      ite_false,List.length_map]
    split
    · exact product_length (by assumption)
    · exact sample_length _

end Lorenz.Plugin.Pipeline
