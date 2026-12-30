import Lorenz.Boundary
import Lorenz.Releases
import Lorenz.Effects
import Lorenz.StepAnalysis
import Lorenz.Owner.Plan

namespace Lorenz.Static
open Store
variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

/-- A direct call site records the code inserted at that boundary. A
successful lookup leaves no choice of fallback implementation. -/
structure CallSite where
  sig : Named.Signature
  link : Providers → Prog Op sig.Input sig.Output
  selected : ∀ env f, env.lookup sig = some f → link env = f.code

/-- A proof-only description of the calls in a block. Completeness ties
the description to the actual linker, including both arms of a branch.
No list of calls is constructed or expanded at run time. -/
structure Calls {A : Type 1} (link : Providers → A) where
  has : CallSite → Prop
  complete : ∀ a b, (∀ c, has c → c.link a = c.link b) → link a = link b

namespace Calls

variable {A B C : Type 1}

def closed (v : A) : Calls (fun _ => v) :=
  ⟨fun _ => False, fun _ _ _ => rfl⟩

def single (c : CallSite) : Calls c.link :=
  ⟨fun s => s = c, fun _ _ same => same c rfl⟩

def map {x : Providers → A} (sx : Calls x) (f : A → B) :
    Calls (fun e => f (x e)) :=
  ⟨sx.has, fun a b same => congrArg f (sx.complete a b same)⟩

def join {x : Providers → A} {y : Providers → B} (sx : Calls x) (sy : Calls y)
    (f : A → B → C) : Calls (fun e => f (x e) (y e)) :=
  ⟨fun c => sx.has c ∨ sy.has c, fun a b same =>
    congr (congrArg f (sx.complete a b fun c h => same c (.inl h)))
      (sy.complete a b fun c h => same c (.inr h))⟩

end Calls

/-- The same local price calculation runs on the original binding or
against abstract procedure interfaces. -/
inductive PriceMode where
  | linked
  | portable

def PriceMode.target : PriceMode → Providers → Providers
  | .linked, _ => .original
  | .portable, env => env

structure LocalPrice.Result where
  direct : Usage
  amortized : Usage
  next : Nat
  marks : List Fact.Mark

def LocalPrice.Described (root : Fact.Tree) (ms : List Fact.Mark) (x : Fact.Tree) : Prop :=
  ∃ m ∈ ms, Fact.Holds root m x

/-- Both prices cover every execution at the given input size. Keep a
ceiling on live size and a set of observations for the continuation. -/
structure LocalPrice (i : Account α) (j : Account β) (link : Providers → Prog Op α β) where
  cost : PriceMode → Nat → List Fact.Mark → LocalPrice.Result
  sound : ∀ mode env a s n root ms, i.size a ≤ n → LocalPrice.Described root ms (i.view a) →
    let r := (link (mode.target env)).run sem a s
    let q := cost mode n ms
    r.2.Le q.direct ∧ Covered i j a r q.amortized ∧
      j.size r.1 ≤ q.next ∧ LocalPrice.Described root q.marks (j.view r.1)

/-- Shared procedure bodies have a compositional summary. Each equality is
erased after checking, so a second use reuses the first price. `weight` is
only a heuristic for choosing between two proved bounds. -/
structure Block (i : Account α) (j : Account β) where
  code : Prog Op α β
  shape : Shape i j code
  growth : Nat
  plan : Offer
  weight : Nat
  correctGrowth : growth = (infer code).growth
  correctOffer : plan = offer code

  /-- Symbolic weight counts a published summary once, regardless of how
  much code it describes. Ordinary static pricing still uses `weight`. -/
  flowWeight : Nat
  summarize : Fact.Analysis
  /-- The original code is cached for direct execution. A different
  environment may replace any named call at its declared interface. -/
  link : Providers → Prog Op α β
  original : link .original = code
  portable : Allowance
  shaped : ∀ env, Shape i j (link env)
  priced : ∀ env, PriceBound i j (link env) portable
  covers : ∀ env n a s, Fact.Describes (summarize n) (i.view a)
    (j.view ((link env).run sem a s).1)
  calls : Calls link
  view : View link
  effects : Effects link
  releases : Releases i j link
  /-- Cache the authority check to avoid expanding shared callees. -/
  allowed : Authority → Bool
  allowed_ok : ∀ env scope, (link env).allowed scope = allowed scope
  localPrice : LocalPrice i j link
  stepAnalysis : StepAnalysis i j link portable.growth
  /-- A source projection always refers to the original code. A replacement
  must supply its own witness, even when its price and clauses match. -/
  owner? : Option (Owner.Witness i j code)

namespace Block

abbrev internal (p : Block i j) := p.allowed .procedure

theorem internal_ok (p : Block i j) (env : Providers) :
    (p.link env).internal = p.internal := p.allowed_ok env .procedure

def flow (p : Block i j) : Fact.Flow := p.summarize Fact.Analysis.allowance

theorem linked_describes (p : Block i j) (env : Providers) (a : α) (s : Nat) :
    Fact.Describes p.flow (i.view a) (j.view ((p.link env).run sem a s).1) :=
  p.covers env Fact.Analysis.allowance a s

theorem describes (p : Block i j) (a : α) (s : Nat) :
    Fact.Describes p.flow (i.view a) (j.view (p.code.run sem a s).1) := by
  simpa only [p.original] using p.linked_describes .original a s

end Block

def Block.sizeQuote (p : Block unitSize j) : Usage := (infer p.code).cost 0

theorem primitive_sound (op : Op α β) (a : α) (s n : Nat) (size : (inputSize op).size a ≤ n) :
    let r := sem op a s
    (outputSize op).size r.1 ≤ (inputSize op).size a + (primitive op).growth ∧
      r.2.Le ((primitive op).cost n) := by
  cases op
  case edit e =>
    have same := congrArg Account.Totals.size (e.same a)
    have charge := Nat.le_trans (e.paid a) (e.mono size)
    simp only [Account.totals] at same
    simp [sem, primitive, inputSize, outputSize, same, Usage.tick, Demand.ofGate,
      Usage.Le, Demand.Le] <;> omega
  case splitQuota =>
    simp only [sem, Quota.split]
    split <;> simp [primitive, inputSize, outputSize, fixed, quotaSize, pair, wordSize, sum,
      Usage.Le, Demand.Le, Usage.tick, splitCost, Demand.ofGate, Demand.zero]
  case pushWord =>
    obtain ⟨b,x⟩ := a
    have := b.fits
    simp only [sem, inputSize, outputSize, primitive, push, bufferSize, pair, wordSize] at *
    split <;> simp [Usage.Le, Demand.Le, Usage.tick, Demand.ofGate, Demand.zero] <;> omega
  case request w =>
    obtain ⟨b,x⟩ := a
    have := b.fits
    simp only [sem, inputSize, outputSize, primitive, bufferSize, pair, wordSize,
      Buffer.reserve, Buffer.reserveUsage, sum] at *
    split <;> (try split) <;>
      simp [pendingSize, Usage.Le, Demand.Le, Usage.tick, Demand.zero, Demand.ofGate] <;> omega
  case write =>
    simp [sem, inputSize, outputSize, primitive, write, pair, free, bufferSize, pendingSize,
      fixed, Usage.Le.refl]
  case push =>
    have := a.fits
    simp only [sem, inputSize, outputSize, primitive, push, bufferSize] at *
    split <;> simp only [List.length_append, List.length_cons, List.length_nil, Usage.Le,
      Demand.Le, Usage.tick, Demand.ofGate, Demand.zero] <;> omega
  case reserve w =>
    have := a.fits
    simp only [inputSize, outputSize, sem, bufferSize] at *
    cases w with
    | zero =>
      simp [primitive, fixed, Buffer.reserve, Buffer.reserveUsage, this, sum, pendingSize,
        Usage.Le.refl]
    | succ w =>
      simp only [primitive, Buffer.reserve, Buffer.reserveUsage, sum]
      split <;> (try split) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, pendingSize, Usage.Le, Demand.Le, Usage.tick, Demand.zero,
          Demand.ofGate] <;> omega
  case testLen =>
    simp only [primitive, sem, outputSize, inputSize, fixed, sum]
    split <;> exact ⟨Nat.le_refl _, .refl _⟩
  case loanGate =>
    simp only [inputSize, outputSize, sem, primitive, bufferSize, Usage.Le, Demand.Le,
      Demand.ofGate] at *
    split <;> omega
  all_goals
    simp [primitive, inputSize, outputSize, sem, fixed, unitSize, bufferSize, pendingSize,
      savedSize, quotaSize, pair, Buffer.empty, Buffer.ofList, Buffer.cells, Pending.finish, Pending.cancel,
      Pending.cancelUsage, Pending.finishUsage, trim, Usage.Le, Demand.Le, Usage.zero, Demand.zero,
      release, Demand.ofGate] <;> omega

/-- Potential alone controls step pricing. Adding backing capacity to
it gives the storage bound needed when a loop returns its headers. -/
theorem primitive_storage (op : Op α β) (a : α) (s : Nat) :
    let i := inputSize op
    let j := outputSize op
    let b := (sem op a s).1
    j.phi b ≤ i.phi a + 2*(primitive op).growth ∧
    j.capacity b + j.phi b ≤ i.capacity a + i.phi a + 2*(primitive op).growth := by
  dsimp only
  cases op
  case edit e =>
    have same := congrArg Account.Totals.phi (e.same a)
    have cap := congrArg Account.Totals.capacity (e.same a)
    simp only [Account.totals] at same cap
    simp [inputSize, outputSize, sem, primitive, same, cap]
  case push =>
    simp only [sem, push]
    split <;> simp [inputSize, outputSize, primitive, bufferSize, Buffer.stock, Stock.ofSize] <;> omega
  case pushWord =>
    obtain ⟨b,x⟩ := a
    simp only [sem, push]
    split <;> simp [inputSize, outputSize, primitive, pair, wordSize, bufferSize, Buffer.stock,
      Stock.ofSize] <;> omega
  case request w =>
    obtain ⟨b,x⟩ := a
    simp only [sem, Buffer.reserve]
    split <;> (try split) <;>
      simp [inputSize, outputSize, primitive, pair, wordSize, sum, pendingSize, bufferSize, Pending.stock,
        Buffer.stock, Stock.ofSize] <;> omega
  case reserve w =>
    simp only [sem, Buffer.reserve]
    split <;> (try split) <;> cases w <;>
      simp [inputSize, outputSize, primitive, Static.fixed, sum, pendingSize, bufferSize, Pending.stock,
        Buffer.stock, Stock.ofSize] <;> omega
  case splitQuota =>
    simp only [sem, Quota.split]
    split <;> simp [inputSize, outputSize, quotaSize, wordSize, pair, sum]
  case testLen =>
    simp only [sem]
    split <;> simp [inputSize, outputSize, sum]
  all_goals
    simp [inputSize, outputSize, primitive, Static.fixed, sem, pair, free, unitSize, pendingSize,
      bufferSize, savedSize, quotaSize, Buffer.stock, Buffer.empty, Buffer.ofList, Pending.stock, Stock.ofSize,
      Pending.finish, Pending.cancel, trim, write] <;> omega

private theorem loop_sound (step : α → Nat → α × Usage) (maxSize growth : Nat) (cost : Usage)
    (per : ∀ a s, i.size a ≤ maxSize →
      Growth i i a (step a s).1 growth ∧ (step a s).2.Le cost)
    (visits : Nat) (a : α) (s : Nat)
    (room : ∀ t, t < visits → i.size a + t*growth ≤ maxSize) :
    Growth i i a (Prog.iter step visits a s).1 (visits*growth) ∧
      (Prog.iter step visits a s).2.Le (cost.times visits) := by
  simp only [Growth] at per ⊢
  induction visits generalizing a s with
  | zero => exact ⟨by simp [Prog.iter], .refl _⟩
  | succ m ih =>
    obtain ⟨grown, usage⟩ := per a s (by simpa using room 0 (by omega))
    have next : ∀ t, t < m → i.size (step a s).1 + t*growth ≤ maxSize := by
      intro t lt
      have bound := room (t+1) (by omega)
      rw [Nat.succ_mul] at bound
      omega
    obtain ⟨more, rest⟩ := ih (step a s).1 ((step a s).2.cells.remaining s) next
    simp only [Prog.iter, Prog.thenRun, Nat.succ_mul, Usage.times]
    exact ⟨by omega, Usage.seq_mono usage rest⟩

theorem Shape.estimate {p : Prog Op α β} (h : Shape i j p) (a : α) (s n : Nat) (size : i.size a ≤ n) :
    let r := p.run sem a s
    Growth i j a r.1 (infer p).growth ∧ r.2.Le ((infer p).cost n) := by
  induction h generalizing n s with
  | skip | unit | ununit | tick | inl | inr =>
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, .refl _⟩
  | assoc =>
    obtain ⟨⟨a,b⟩,c⟩ := a
    simp only [Growth, infer, Prog.run, fixed, pair, Nat.add_assoc]
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, .refl _⟩
  | swap =>
    simp only [Growth, infer, Prog.run, fixed, pair]
    exact ⟨by omega, .refl _⟩
  | dist =>
    obtain ⟨x, y⟩ := a
    cases x <;> exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, .refl _⟩
  | prim op =>
    obtain ⟨len,cost⟩ := primitive_sound op a s n size
    exact ⟨⟨len, (primitive_storage op a s).2⟩, cost⟩
  | @seq _ _ _ x y _ _ _ _ _ ih ik =>
    obtain ⟨⟨len,cap⟩, first⟩ := ih a s n size
    obtain ⟨⟨len',cap'⟩, last⟩ := ik (x.run sem a s).1 ((x.run sem a s).2.cells.remaining s)
      (n + (infer x).growth) (by omega)
    simp only [Growth, infer, Prog.run, Prog.thenRun]
    exact ⟨by omega, Usage.seq_mono first last⟩
  | first _ ih =>
    simp only [pair] at size
    obtain ⟨⟨len,cap⟩, bound⟩ := ih a.1 s n (by omega)
    simp only [Growth, Prog.run, infer, pair]
    exact ⟨by omega, bound⟩
  | branch _ _ ih ik =>
    cases a with
    | inl x =>
      obtain ⟨⟨len,cap⟩, bound⟩ := ih x s n size
      simp only [Growth, Prog.run, infer, sum, Sum.elim_inl]
      exact ⟨by omega, bound.trans (Usage.le_join_left ..)⟩
    | inr y =>
      obtain ⟨⟨len,cap⟩, bound⟩ := ik y s n size
      simp only [Growth, Prog.run, infer, sum, Sum.elim_inr]
      exact ⟨by omega, bound.trans (Usage.le_join_right ..)⟩
  | @loop _ body visits _ _ ih =>
    simp only [Prog.run, infer]
    apply loop_sound _ (n + (visits-1)*(infer body).growth) _ _ (fun a s => ih a s _) _ _ _
    intro t lt
    exact Nat.add_le_add size (Nat.mul_le_mul_right _ (by omega))
  | call _ ih =>
    obtain ⟨grow, bound⟩ := ih a s n size
    exact ⟨grow, Usage.invoke_mono bound⟩

theorem Shape.sound {p : Prog Op α β} (h : Shape i j p) (a : α) (s n : Nat) (size : i.size a ≤ n) :
    let r := p.run sem a s
    j.size r.1 ≤ i.size a + (infer p).growth ∧ r.2.Le ((infer p).cost n) := by
  obtain ⟨growth,price⟩ := h.estimate a s n size
  exact ⟨growth.1,price⟩

theorem Block.sound (p : Block i j) (a : α) (s n : Nat) (size : i.size a ≤ n) :
    (p.code.run sem a s).2.Le ((infer p.code).cost n) := (p.shape.sound a s n size).2

theorem Block.sizeQuote_sound (p : Block unitSize j) (s : Nat) :
    (p.code.run sem () s).2.Le p.sizeQuote := p.sound () s 0 (Nat.le_refl _)

end Lorenz.Static
