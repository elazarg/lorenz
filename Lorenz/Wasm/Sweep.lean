import Lorenz.Wasm.WordCheck
import Lorenz.Wasm.Search

/-!
# A finite set of calls to one checked word function

An invocation in position `i` passes `i` in one particular argument.
The remaining arguments may vary independently across calls. Recover a
path bound for each index from the validated bytes and add those bounds.
The ordinary image limits continue to apply to every invocation.
-/
namespace Lorenz.Wasm

structure Sweep where
  slot : Nat
  count : Nat
  limit : Option Nat := none
  deriving Repr, DecidableEq

namespace Sweep

variable (s : Sweep) {spec : Spec} {bytes : ByteArray} (c : Certificate spec bytes)

private def region (i : Nat) : Domain :=
  Domain.full.put s.slot (.literal (BitVec.ofNat 32 i))

/-- Specialize the analyzer on one argument only. An inconclusive
analysis keeps the original certificate. In either case, the per-call
resource bound can never exceed that certificate. -/
def atIndex (i : Nat) : Fact :=
  match c.target.body.analyze (s.region i) c.target.arity with
  | none => ⟨.any,c.bound⟩
  | some q => ⟨q.range,⟨min q.cost.ops c.bound.ops,min q.cost.stack c.bound.stack,
      min q.cost.control c.bound.control⟩⟩

theorem atIndex_le (i : Nat) : (s.atIndex c i).cost.Le c.bound := by
  unfold atIndex
  split
  · exact .refl _
  · exact ⟨Nat.min_le_right ..,Nat.min_le_right ..,Nat.min_le_right ..⟩

def output (env : Env) := (c.target.body.eval env c.target.arity).getD 0
def spent (env : Env) := (c.target.body.spent env c.target.arity).ops

theorem atIndex_sound {env : Env} {i : Nat} (arg : env s.slot = BitVec.ofNat 32 i) :
    c.target.body.eval env c.target.arity = some (output c env) ∧
    spec c.target env (output c env) ∧ (s.atIndex c i).range.Contains (output c env) ∧
    (c.target.body.spent env c.target.arity).Le (s.atIndex c i).cost := by
  obtain ⟨w,ev,paid,correct⟩ := c.sound env
  simp only [output,ev,Option.getD_some]
  refine ⟨trivial,correct,?_⟩
  have inputs : (s.region i).Models env := by
    intro slot
    unfold region Domain.put
    split
    · next h => rw [h,arg]; exact Range.lit_ok _
    · exact Range.any_ok _
  unfold atIndex
  split
  · exact ⟨Range.any_ok _,paid⟩
  · next h =>
    obtain ⟨v,ev',val,cost⟩ := Body.analyze_sound h inputs
    cases Option.some.inj (ev'.symm.trans ev)
    exact ⟨val,Nat.le_min.mpr ⟨cost.1,paid.1⟩,
      Nat.le_min.mpr ⟨cost.2.1,paid.2.1⟩,Nat.le_min.mpr ⟨cost.2.2,paid.2.2⟩⟩

def debit (i : Nat) := (s.atIndex c i).cost.ops

/-- Charge once per occurrence, even for repeated indices. -/
def total (indices : List Nat) := (indices.map (s.debit c)).sum
def ops := s.total c (List.range s.count)

theorem total_le (indices : List Nat) :
    s.total c indices ≤ indices.length * c.bill.ops := by
  induction indices with
  | nil => simp [total]
  | cons i is ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (s.atIndex_le c i).1

theorem ops_le : s.ops c ≤ s.count * c.bill.ops := by
  simpa only [ops,List.length_range] using s.total_le c (List.range s.count)

variable {cap : Bill} {fuel : Nat}

/-- Give each call at most the original operation cap and at most the
unspent balance. Feed every refund into the next call. -/
def run (code : ByteArray) (limit : Bill) (args : Nat → Env) :
    List Nat → Nat → Option (List Word × Nat)
  | [],balance => some ([],balance)
  | i :: is,balance => do
    let grant := min limit.ops balance
    let (w,left) ← execute code (args i) {limit with ops := grant}
    let (ws,rest) ← run code limit args is (balance - grant + left)
    return (w :: ws,rest)

private theorem step (fits : c.bill.Fits cap) {env : Env} {i : Nat}
    (arg : env s.slot = BitVec.ofNat 32 i) (paid : s.debit c i ≤ fuel) :
    let grant := min cap.ops fuel
    ∃ left, execute bytes env {cap with ops := grant} = some (output c env,left) ∧
      grant = left + spent c env ∧ spent c env ≤ s.debit c i := by
  obtain ⟨ev,_,_,cost⟩ := s.atIndex_sound c arg
  have le := s.atIndex_le c i
  have enough : (c.target.price bytes.size (s.atIndex c i).cost).Fits
      {cap with ops := min cap.ops fuel} :=
    ⟨Nat.le_min.mpr ⟨Nat.le_trans le.1 fits.1,paid⟩,
      Nat.le_trans le.2.1 fits.2.1,Nat.le_trans le.2.2 fits.2.2.1,fits.2.2.2⟩
  obtain ⟨left,ok,charge⟩ := Module.funded_path ev cost enough
  exact ⟨left,by rw [execute,c.decoded]; exact ok,charge,cost.1⟩

theorem funded (fits : c.bill.Fits cap) (args : Nat → Env) (indices : List Nat)
    (arg : ∀ i ∈ indices, args i s.slot = BitVec.ofNat 32 i)
    (paid : s.total c indices ≤ fuel) :
    ∃ left, run bytes cap args indices fuel = some (indices.map (fun i => output c (args i)),left) ∧
      fuel = left + (indices.map (fun i => spent c (args i))).sum ∧
      (indices.map (fun i => spent c (args i))).sum ≤ s.total c indices := by
  induction indices generalizing fuel with
  | nil => exact ⟨fuel,rfl,(Nat.add_zero _).symm,Nat.le_refl _⟩
  | cons i is ih =>
    have split : s.total c (i::is) = s.debit c i + s.total c is := by
      simp only [total,List.map_cons,List.sum_cons]
    rw [split] at paid
    obtain ⟨k,ok,used,le⟩ := s.step c (fuel := fuel) fits (arg i (by simp)) (by omega)
    have floor := Nat.min_le_right cap.ops fuel
    obtain ⟨left,done,eq,bound⟩ := ih (fuel := fuel - min cap.ops fuel + k)
      (fun j hj => arg j (List.mem_cons_of_mem i hj)) (by omega)
    simp only [List.map_cons,List.sum_cons,split]
    refine ⟨left,?_,by omega,Nat.add_le_add le bound⟩
    simp [run,ok,done]

/-- For the advertised sweep, every output satisfies the original
source contract and lies in its index-specific interval. The aggregate
grant covers every call, even when a final call receives less than the
unrestricted worst case. -/
theorem checked (fits : c.bill.Fits cap) (args : Nat → Env)
    (arg : ∀ i < s.count, args i s.slot = BitVec.ofNat 32 i)
    (paid : s.ops c ≤ fuel) :
    let indices := List.range s.count
    (∃ left, run bytes cap args indices fuel = some (indices.map (fun i => output c (args i)),left) ∧
      fuel = left + (indices.map (fun i => spent c (args i))).sum ∧
      (indices.map (fun i => spent c (args i))).sum ≤ s.ops c) ∧
    ∀ i < s.count, spec c.target (args i) (output c (args i)) ∧
      (s.atIndex c i).range.Contains (output c (args i)) := by
  refine ⟨s.funded c fits args _ (fun i h => arg i (List.mem_range.mp h)) paid,?_⟩
  intro i h
  have valid := s.atIndex_sound c (arg i h)
  exact ⟨valid.2.1,valid.2.2.1⟩

variable (req : Request) (a : Artifact spec)

/-- A valid sweep names an existing parameter. Limiting the search to
256 invocations bounds the number of analyses of each candidate. -/
def Admissible : Prop :=
  0 < s.count ∧ s.count ≤ 256 ∧ s.slot < a.checked.target.arity ∧
    a.bill.Fits (req.limit a.bill) ∧ a.receiptBytes ≤ req.receiptLimit a.receiptBytes

instance : Decidable (s.Admissible req a) := by unfold Admissible; infer_instance

private def within (work : Nat) : Prop :=
  match s.limit with
  | none => True
  | some n => work ≤ n

private instance (work : Nat) : Decidable (s.within work) := by
  unfold within; split <;> infer_instance

def Fits : Prop := s.Admissible req a ∧ s.within (s.ops a.checked)

instance : Decidable (s.Fits req a) := by unfold Fits; infer_instance

private def key (req : Request) (a : Artifact spec) (work : Nat) : List Nat :=
  (if req.minimizeRequest then work else 0) :: (a.bill.rank req.minimize ++ [work,a.receiptBytes])

def rank := key req a (s.ops a.checked)

private abbrev Priced (spec : Spec) := Artifact spec × Nat

/-- Analyze each image that fits the ordinary limits once. Reuse this
number for admission, ranking, the frontier and refusal diagnostics. -/
private def priced (xs : List (Artifact spec)) : List (Priced spec) :=
  (xs.filter fun x => decide (s.Admissible req x)).map fun x => (x,s.ops x.checked)

private def fitting (xs : List (Priced spec)) := xs.filter fun x => decide (s.within x.2)
private def score (x : Priced spec) := key req x.1 x.2

private def pick (xs : List (Priced spec)) := (xs.minOn? (score req)).map Prod.fst

/-- Consider all validated inputs. A proposal dominated on unrestricted
calls can win on the specified sequence of arguments. -/
def choose (xs : List (Artifact spec)) : Option (Artifact spec) :=
  pick req (s.fitting (s.priced req xs))

section
variable {s req a} {xs : List (Artifact spec)}

private theorem candidate {n : Nat} :
    (a,n) ∈ s.fitting (s.priced req xs) ↔ a ∈ xs ∧ s.Fits req a ∧ s.ops a.checked = n := by
  simp only [fitting,priced,List.mem_filter,List.mem_map,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,⟨member,eligible⟩,rfl,rfl⟩,paid⟩
    exact ⟨member,⟨eligible,paid⟩,rfl⟩
  · rintro ⟨member,⟨eligible,paid⟩,rfl⟩
    exact ⟨⟨a,⟨member,eligible⟩,rfl,rfl⟩,paid⟩

theorem refused_iff : s.choose req xs = none ↔ ∀ a ∈ xs, ¬s.Fits req a := by
  rw [choose,pick,Option.map_eq_none_iff,← Option.not_isSome_iff_eq_none,List.isSome_minOn?_iff]
  constructor
  · intro h x member fits
    exact h (List.ne_nil_of_mem (candidate.mpr ⟨member,fits,rfl⟩))
  · intro h nonempty
    obtain ⟨⟨x,n⟩,m⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact h x (candidate.mp m).1 (candidate.mp m).2.1

theorem optimal (ok : s.choose req xs = some a) :
    a ∈ xs ∧ s.Fits req a ∧ ∀ b ∈ xs, s.Fits req b → s.rank req a ≤ s.rank req b := by
  obtain ⟨⟨x,n⟩,chosen,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨member,fits,rfl⟩ := candidate.mp (List.minOn?_mem chosen)
  refine ⟨member,fits,?_⟩
  intro b mb can
  have le := List.apply_get_minOn?_le_of_mem (f := score req)
    (candidate.mpr ⟨mb,can,rfl⟩)
  rw [Option.get_of_eq_some _ chosen] at le
  exact le

theorem least_ops (goal : req.minimizeRequest) (ok : s.choose req xs = some a)
    {b : Artifact spec} (member : b ∈ xs) (fits : s.Fits req b) :
    s.ops a.checked ≤ s.ops b.checked := by
  have le := (optimal ok).2.2 b member fits
  simp only [rank,key,goal,ite_true,List.cons_le_cons_iff] at le
  exact le.elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1)

end

/-- This frontier contains only fitting candidates. Compare aggregate
operations *as well as* every deployment dimension and receipt bytes.
Keep one representative for ties, then sort by the selected objective.
The optimizer itself examines the entire unpruned set. -/
private def frontier (xs : List (Priced spec)) : List (Artifact spec) :=
  let dominates := fun (x y : Priced spec) => x.2 ≤ y.2 && x.1.dominates y.1
  let kept := xs.foldl (insertBest dominates) []
  let ordered := kept.mergeSort fun x y => decide (score req x ≤ score req y)
  ordered.map Prod.fst

private def explain (xs : List (Artifact spec)) (priced : List (Priced spec)) : String := Id.run do
  if xs.all (fun x => s.slot ≥ x.checked.target.arity) then
    return s!"sweep slot {s.slot} is outside the function parameters"
  if let some cap := s.limit then
    if let some n := (priced.map Prod.snd).min? then
      return s!"sweep of {s.count} calls needs a ceiling of {n} guest operations among fitting builds, --request-ops allows {cap}"
  return explainMiss req (xs.map Artifact.describe).eraseDups

/-- Like `Wasm.solve`, validate every explicit submission even when a
generated proposal would win. Use the same per-image caps. Only
`--min request-ops` makes the aggregate the primary objective. -/
def solve (proposals : List Proposal)
    (validate : (bytes : ByteArray) → Except String (Certificate spec bytes))
    (submitted : List Proposal := []) : Except String (Solution spec req) := do
  unless 0 < s.count && s.count ≤ 256 do throw "sweep count must be between 1 and 256"
  let inputs := (← validated (fun xs x => x :: xs) proposals validate submitted).reverse
  let prices := s.priced req inputs
  let eligible := s.fitting prices
  match ok : pick req eligible with
  | none => throw (s.explain req inputs prices)
  | some best =>
    have chosen : s.choose req inputs = some best := ok
    have fits := (optimal chosen).2.1.1.2.2.2
    return ⟨best,fits.1,fits.2,frontier req eligible⟩

end Sweep
end Lorenz.Wasm
