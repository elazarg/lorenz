import Lorenz.Storage
import Lorenz.LocalPrice
import Lorenz.StepPricing
import Lorenz.Owner.Witness

/-! Compositional block constructors cache bounds and the proofs that
keep them valid under every allowed change of procedure bindings. -/
namespace Lorenz.Static
open Store
variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

namespace Block

/-- Package a closed implementation with its own proved transfer. The
proof only refers to `p.code`, so this freezes that implementation under
every provider environment. Open calls supply a separate uniform proof. -/
def withFlow (p : Block i j) (f : Fact.Flow)
    (h : ∀ a s, Fact.Describes f (i.view a) (j.view (p.code.run sem a s).1)) : Block i j :=
  { p with
    localPrice := .leaf p.code p.shape f h
    stepAnalysis := p.correctGrowth.symm ▸ StepAnalysis.closed p.code p.shape f h
    flowWeight := 1
    summarize := Fact.Analysis.single f
    link := fun _ => p.code
    original := rfl
    calls := .closed p.code
    allowed_ok := fun _ scope => p.original ▸ p.allowed_ok .original scope
    view := .closed p.code
    releases := .closed p.code f h
    effects := ⟨p.effects.maySpend, fun t no _ a s => by
      simpa only [p.original] using p.effects.quiet t no .original a s⟩
    portable := ⟨p.growth, p.plan, .zero⟩
    shaped := fun _ => p.shape
    priced := fun _ => by
      rw [p.correctGrowth, p.correctOffer]
      exact .ofShape p.shape
    covers := fun _ n a s => Fact.Describes.single (h a s) n }

def leaf (p : Prog Op α β) (h : Shape i j p)
    (f : Fact.Flow := Fact.forget)
    (describes : ∀ a s, Fact.Describes f (i.view a) (j.view (p.run sem a s).1) :=
      by intro a s; exact Fact.forget_sound _ _)
    (owner? : Option (Owner.Witness i j p) := none) : Block i j :=
  ⟨p, h, (infer p).growth, offer p, 1, rfl, rfl, 1, Fact.Analysis.single f,
    fun _ => p, rfl, costOf p, fun _ => h, fun _ => .ofShape h,
    fun _ n a s => Fact.Describes.single (describes a s) n, .closed p, .closed p,
    .closed p, .closed p f describes, p.allowed, fun _ _ => rfl, .leaf p h f describes,
    .closed p h f describes, owner?⟩

def skip : Block i i :=
  leaf .skip .skip Fact.Flow.same (fun _ _ => Fact.Describes.same _) (some ⟨.skip, fun _ _ => rfl⟩)

def tick (n : Nat) : Block i i :=
  leaf (.tick n) .tick Fact.Flow.same (fun _ _ => Fact.Describes.same _)
    (some ⟨.tick n, fun _ _ => rfl⟩)

def prim (op : Op α β) : Block (inputSize op) (outputSize op) :=
  let p := leaf (.prim op) (.prim op) (Transfer.primitive op) (Transfer.primitive_ok op)
  { p with releases := .primitive op, localPrice := LocalPrice.focus op p.localPrice,
           stepAnalysis := .primitive op, owner? := Owner.Witness.prim op }

def seq (x : Block i j) (y : Block j k) : Block i k :=
  ⟨.seq x.code y.code, .seq x.shape y.shape, x.growth + y.growth, x.plan.seq y.plan,
    1 + x.weight + y.weight, by rw [x.correctGrowth, y.correctGrowth, infer],
    by rw [x.correctOffer, y.correctOffer, offer],
    1 + x.flowWeight + y.flowWeight,
    Fact.Analysis.seq x.flowWeight y.flowWeight x.summarize y.summarize,
    fun env => .seq (x.link env) (y.link env),
    by rw [x.original, y.original], x.portable.seq y.portable,
    fun env => .seq (x.shaped env) (y.shaped env),
    fun env => (x.priced env).seq (y.priced env),
    fun env n a s =>
      let r := (x.link env).run sem a s
      Fact.Describes.seq (fun fuel => x.covers env fuel a s)
        (fun fuel => y.covers env fuel r.1 (r.2.cells.remaining s))
        x.flowWeight y.flowWeight n,
    x.calls.join y.calls Prog.seq,
    x.view.join y.view (fun p q => .seq p q) (by
      intro p q r t h k
      funext a s
      simp only [Prog.run, h, k]),
    x.effects.seq y.effects, x.releases.seq y.releases x.flowWeight y.flowWeight,
    fun scope => x.allowed scope && y.allowed scope,
    fun env scope => by rw [Prog.allowed, x.allowed_ok, y.allowed_ok],
    x.localPrice.seq y.localPrice, x.stepAnalysis.seq y.stepAnalysis x.priced,
    do return (← x.owner?).seq (← y.owner?)⟩

def first (x : Block i j) : Block (pair i k) (pair j k) :=
  ⟨.first x.code, .first x.shape, x.growth, x.plan, 1 + x.weight,
    by rw [x.correctGrowth, infer], by rw [x.correctOffer, offer],
    1 + x.flowWeight, Fact.Analysis.first x.summarize,
    fun env => .first (x.link env), by rw [x.original], x.portable,
    fun env => .first (x.shaped env), fun env => (x.priced env).first,
    fun env n a s =>
      Fact.Describes.first (fun fuel => x.covers env fuel a.1 s) (k.view a.2) n,
    x.calls.map Prog.first,
    x.view.map (fun p => .first p) (by
      intro p q h
      funext a s
      simp only [Prog.run, h]),
    x.effects.first, x.releases.first, x.allowed, x.allowed_ok, .first x, x.stepAnalysis.first,
    x.owner?.map (·.first)⟩

def swap : Block (pair i j) (pair j i) :=
  leaf .swap .swap Fact.Flow.swap (fun _ _ => Fact.Describes.swap _ _)
    (some ⟨.swap, fun _ _ => rfl⟩)

def second (x : Block i j) : Block (pair k i) (pair k j) := .seq .swap (.seq (.first x) .swap)

def unit : Block i (pair i unitSize) :=
  leaf .unit .unit Fact.Flow.unit (fun _ _ => Fact.Describes.unit _)
    (some ⟨.unit, fun _ _ => rfl⟩)

def ununit : Block (pair i unitSize) i :=
  leaf .ununit .ununit Fact.Flow.ununit (fun _ _ => Fact.Describes.ununit _)
    (some ⟨.ununit, fun _ _ => rfl⟩)

def dist : Block (pair (sum i j) k) (sum (pair i k) (pair j k)) :=
  leaf .dist .dist Fact.Flow.dist (by
    rintro ⟨x,y⟩ _
    cases x
    · exact Fact.Describes.distLeft _ _
    · exact Fact.Describes.distRight _ _)
    (some ⟨.dist, by rintro ⟨a,b⟩ s; cases a <;> rfl⟩)

def assoc : Block (pair (pair i j) k) (pair i (pair j k)) :=
  leaf .assoc .assoc Fact.Flow.assoc (fun _ _ => Fact.Describes.assoc _ _ _)
    (some ⟨.assoc, fun _ _ => rfl⟩)

def inl : Block i (sum i j) :=
  leaf .inl .inl Fact.Flow.inl (fun _ _ => Fact.Describes.inl _)
    (some ⟨.inl, fun _ _ => rfl⟩)

def inr : Block j (sum i j) :=
  leaf .inr .inr Fact.Flow.inr (fun _ _ => Fact.Describes.inr _)
    (some ⟨.inr, fun _ _ => rfl⟩)

def branch (x : Block i k) (y : Block j k) : Block (sum i j) k :=
  ⟨.branch x.code y.code, .branch x.shape y.shape, max x.growth y.growth, x.plan.join y.plan,
    1 + x.weight + y.weight, by rw [x.correctGrowth, y.correctGrowth, infer],
    by rw [x.correctOffer, y.correctOffer, offer],
    1 + x.flowWeight + y.flowWeight,
    Fact.Analysis.branch x.flowWeight y.flowWeight x.summarize y.summarize,
    fun env => .branch (x.link env) (y.link env),
    by rw [x.original, y.original], x.portable.join y.portable,
    fun env => .branch (x.shaped env) (y.shaped env),
    fun env => (x.priced env).join (y.priced env), by
      rintro env n (a|b) s
      · exact Fact.Describes.branchLeft (fun fuel => x.covers env fuel a s) y.summarize
          x.flowWeight y.flowWeight n
      · exact Fact.Describes.branchRight (fun fuel => y.covers env fuel b s) x.summarize
          x.flowWeight y.flowWeight n,
    x.calls.join y.calls Prog.branch,
    x.view.join y.view (fun p q => .branch p q) (by
      intro p q r t h k
      funext a s
      simp only [Prog.run, h, k]),
    x.effects.branch y.effects, x.releases.branch y.releases x.flowWeight y.flowWeight,
    fun scope => x.allowed scope && y.allowed scope,
    fun env scope => by rw [Prog.allowed, x.allowed_ok, y.allowed_ok],
    x.localPrice.branch y.localPrice, x.stepAnalysis.branch y.stepAnalysis,
    do return (← x.owner?).branch (← y.owner?)⟩

def loop (n : Nat) (x : Block i i) : Block i i :=
  ⟨.loop n x.code, .loop x.shape, n * x.growth, x.plan.times n, 1 + x.weight,
    by rw [x.correctGrowth, infer], by rw [x.correctOffer, offer],
    1 + n * x.flowWeight, Fact.Analysis.loop n x.flowWeight x.summarize,
    fun env => .loop n (x.link env), by rw [x.original], x.portable.times n,
    fun env => .loop (x.shaped env), fun env => (x.priced env).times n,
    fun env => Fact.Analysis.loop_sound i.view ((x.link env).run sem) x.summarize
      (x.covers env) n x.flowWeight,
    x.calls.map (Prog.loop n),
    x.view.map (fun p => .loop n p) (by
      intro p q h
      funext a s
      simp only [Prog.run, h]),
    x.effects.loop n, x.releases.loop n x.flowWeight, x.allowed, x.allowed_ok, .loop x n,
    .summary (u := x.portable.times n) (fun e => (x.priced e).times n)
      Fact.forget (fun _ _ _ => Fact.forget_sound _ _), none⟩

/-- Named loops have a type that bounds changes in the fixed cells. -/
def counted {t : Kind} (n : Nat) (x : Block t.measure t.measure) : Block t.measure t.measure :=
  { loop n x with
    portable := t.storage.price x.portable n
    priced := fun env => (x.priced env).reuse (x.shaped env) n }

def call (x : Block i j) : Block i j :=
  ⟨.call x.code, .call x.shape, x.growth, x.plan.invoke, 1 + x.weight,
    by rw [x.correctGrowth, infer], by rw [x.correctOffer, offer],
    1 + x.flowWeight, Fact.Analysis.call x.summarize,
    fun env => .call (x.link env), by rw [x.original], x.portable.invoke,
    fun env => .call (x.shaped env), fun env => (x.priced env).invoke,
    fun env n a s => Fact.Describes.call (fun fuel => x.covers env fuel a s) n,
    x.calls.map Prog.call,
    x.view.map (fun p => .call p) (by
      intro p q h
      funext a s
      simp only [Prog.run, h]),
    x.effects.call, x.releases.call, x.allowed, x.allowed_ok, x.localPrice.call,
    x.stepAnalysis.call, x.owner?.map (·.call)⟩

/-- Narrow the local estimate at a typed ownership boundary. -/
def cut {a b : Kind} (p : Block a.measure b.measure) : Block a.measure b.measure :=
  { p with localPrice := p.localPrice.cut }

end Block

end Lorenz.Static
