import Lorenz.Wasm.Range

/-!
# Recovering facts from target code

Analyze a region of possible arguments. Every successful result proves
a value interval, absence of traps and a bound on the executed path.
An unknown branch needs both proofs. A statically dead branch needs none.
-/
namespace Lorenz.Wasm

abbrev Domain := Nat → Range

def Domain.Models (ρ : Domain) (env : Env) := ∀ i, (ρ i).Contains (env i)

/-- No prior information about arguments or locals. -/
def Domain.full : Domain := fun _ => .any

theorem Domain.full_models (env : Env) : Domain.full.Models env := fun _ => Range.any_ok _

def Domain.put (ρ : Domain) (i : Nat) (x : Range) : Domain :=
  fun j => if j = i then x else ρ j

theorem Domain.Models.put {ρ : Domain} {env : Env} (h : ρ.Models env) (i : Nat)
    {r : Range} {w : Word} (ok : r.Contains w) : (ρ.put i r).Models (store env i w) := by
  intro j
  unfold Domain.put store
  split
  · exact ok
  · exact h _

structure Fact where
  range : Range
  cost : Cost
  deriving DecidableEq, Repr

def Fact.Sound (q : Fact) (val : Option Word) (spent : Cost) :=
  ∃ w, val = some w ∧ q.range.Contains w ∧ spent.Le q.cost

def Expr.analyze (ρ : Domain) : Expr → Option Fact
  | .const w => some ⟨Range.literal w,⟨1,1,0⟩⟩
  | .get i => some ⟨ρ i,⟨1,1,0⟩⟩
  | .eqz x => do
    let a ← x.analyze ρ
    return ⟨a.range.eqz,a.cost.unary⟩
  | .bin op x y => do
    let a ← x.analyze ρ
    let b ← y.analyze ρ
    return ⟨← Range.binary op a.range b.range,a.cost.binary b.cost⟩
  | .select x y c => do
    let a ← x.analyze ρ
    let b ← y.analyze ρ
    let t ← c.analyze ρ
    return ⟨t.range.choose a.range b.range,a.cost.select b.cost t.cost⟩
  | .branch c x y => do
    let t ← c.analyze ρ
    if t.range.hi = 0 then
      let b ← y.analyze ρ
      return ⟨b.range,t.cost.enter b.cost⟩
    if 0 < t.range.lo then
      let a ← x.analyze ρ
      return ⟨a.range,t.cost.enter a.cost⟩
    let a ← x.analyze ρ
    let b ← y.analyze ρ
    return ⟨t.range.choose a.range b.range,t.cost.enter (a.cost.join b.cost)⟩

variable {ρ : Domain} {env : Env} {q : Fact}

theorem Expr.analyze_sound {e : Expr} (h : e.analyze ρ = some q) (inputs : ρ.Models env) :
    q.Sound (e.eval env) (e.spent env) := by
  induction e generalizing q with
  | const v =>
    cases h
    exact ⟨_,rfl,Range.lit_ok v,.refl _⟩
  | get i =>
    cases h
    exact ⟨_,rfl,inputs i,.refl _⟩
  | eqz x ih =>
    simp only [analyze,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,hx,rfl⟩ := h
    obtain ⟨a,ea,ha,ca⟩ := ih hx
    exact ⟨_,by simp only [eval,ea,Option.map_some],Range.eqz_ok ha,ca.unary⟩
  | bin op x y ix iy =>
    simp only [analyze,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,hx,_,hy,_,ok,rfl⟩ := h
    obtain ⟨a,ea,ha,ca⟩ := ix hx
    obtain ⟨b,eb,hb,cb⟩ := iy hy
    obtain ⟨v,eq,hv⟩ := Range.binary_ok ha hb ok
    exact ⟨v,by simp [eval,ea,eb,eq],hv,ca.binary cb⟩
  | select x y c ix iy ic =>
    simp only [analyze,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,hx,_,hy,_,hc,rfl⟩ := h
    obtain ⟨a,ea,ha,ca⟩ := ix hx
    obtain ⟨b,eb,hb,cb⟩ := iy hy
    obtain ⟨v,ec,ht,ct⟩ := ic hc
    exact ⟨_,by simp only [eval,ea,eb,ec,bind,Option.bind_some,pure],Range.choose_ok ht ha hb,
      ca.select cb ct⟩
  | branch c x y ic ix iy =>
    simp only [analyze,bind,Option.bind_eq_some_iff,pure] at h
    obtain ⟨_,hc,ok⟩ := h
    obtain ⟨v,ec,ht,ct⟩ := ic hc
    simp only [eval,spent,ec,bind,Option.bind_some,Option.some.injEq]
    split at ok
    · rename_i hz
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨_,hy,rfl⟩ := ok
      obtain ⟨b,eb,hb,cb⟩ := iy hy
      simp only [Range.of_zero ht hz,ite_true]
      exact ⟨_,eb,hb,ct.enter cb⟩
    split at ok
    · rename_i nz
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨_,hx,rfl⟩ := ok
      obtain ⟨a,ea,ha,ca⟩ := ix hx
      simp only [Range.of_pos ht nz,ite_false]
      exact ⟨_,ea,ha,ct.enter ca⟩
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,hx,_,hy,rfl⟩ := ok
    obtain ⟨a,ea,ha,ca⟩ := ix hx
    obtain ⟨b,eb,hb,cb⟩ := iy hy
    refine ⟨_,?_,Range.choose_ok ht ha hb,ct.enter ?_⟩
    · split <;> assumption
    · split
      · exact cb.right _
      · exact ca.left _

def Body.analyze (ρ : Domain) (slot : Nat) : Body → Option Fact
  | .ret e => do
    let x ← e.analyze ρ
    return ⟨x.range,x.cost.unary⟩
  | .save e rest => do
    let x ← e.analyze ρ
    let k ← rest.analyze (ρ.put slot x.range) (slot+1)
    return ⟨k.range,x.cost.save k.cost⟩
  | .update i e rest => do
    let x ← e.analyze ρ
    let k ← rest.analyze (ρ.put i x.range) slot
    return ⟨k.range,x.cost.save k.cost⟩

theorem Body.analyze_sound {b : Body} {slot : Nat}
    (h : b.analyze ρ slot = some q) (inputs : ρ.Models env) :
    q.Sound (b.eval env slot) (b.spent env slot) := by
  induction b generalizing ρ env q slot with
  | ret e =>
    simp only [analyze,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,he,rfl⟩ := h
    obtain ⟨v,ev,hv,cv⟩ := Expr.analyze_sound he inputs
    exact ⟨v,ev,hv,cv.unary⟩
  | save e rest ih | update _ e rest ih =>
    simp only [analyze,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,he,_,hk,rfl⟩ := h
    obtain ⟨v,ev,hv,cv⟩ := Expr.analyze_sound he inputs
    obtain ⟨w,ew,hw,cw⟩ := ih hk (inputs.put _ hv)
    simp only [eval,spent,ev,bind,Option.bind_some,Option.getD_some]
    exact ⟨w,ew,hw,cv.save cw⟩

end Lorenz.Wasm
