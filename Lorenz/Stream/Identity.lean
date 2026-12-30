import Lorenz.Stream.Model
import Lorenz.Loan.Alpha

/-!
# Reusing an unchanged stage

Relinking rebuilds all the visible definitions. A stage with a complicated
body may be identical in both builds. Compare the primitive operations
directly. Compare resolved read-only calls up to renaming within their
private scopes. A helper name alone cannot witness equal behavior.
-/
namespace Lorenz.Stream.Identity
open Scalar

private abbrev Match {α : Type} (x y : α) := Option (PLift (x = y))

private def atom {α : Type} [DecidableEq α] (x y : α) : Match x y :=
  if h : x = y then some ⟨h⟩ else none

private def expr : (a b : Expr) → Match a b
  | .lit x, .lit y => do
    let ⟨h⟩ ← atom x y
    return ⟨by rw [h]⟩
  | .var x, .var y => do
    let ⟨h⟩ ← atom x y
    return ⟨by rw [h]⟩
  | .unary u x, .unary v y => do
    let ⟨op⟩ ← atom u v
    let ⟨t⟩ ← expr x y
    return ⟨by rw [op,t]⟩
  | .bin u x s, .bin v y t => do
    let ⟨op⟩ ← atom u v
    let ⟨left⟩ ← expr x y
    let ⟨right⟩ ← expr s t
    return ⟨by rw [op,left,right]⟩
  | .select i x s, .select j y t => do
    let ⟨test⟩ ← expr i j
    let ⟨left⟩ ← expr x y
    let ⟨right⟩ ← expr s t
    return ⟨by rw [test,left,right]⟩
  | _, _ => none

private def scan : (a b : Scan) → Match a b
  | .each i x, .each j y => do
    let ⟨r⟩ ← atom i j
    let ⟨k⟩ ← atom x y
    return ⟨by rw [r,k]⟩
  | .times n, .times m => do
    let ⟨h⟩ ← atom n m
    return ⟨by rw [h]⟩
  | .zip i j x y, .zip k l a b => do
    let ⟨h⟩ ← atom (i,j,x,y) (k,l,a,b)
    return ⟨by simp at h; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; rfl⟩
  | .merge i j x y p s, .merge k l a b q t => do
    let ⟨h⟩ ← atom (i,j,x,y,s) (k,l,a,b,t)
    let ⟨e⟩ ← expr p q
    return ⟨by simp at h; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; rw [e]⟩
  | _, _ => none

private def action : (a b : Act) → Match a b
  | .assign x a, .assign y b => do
    let ⟨h⟩ ← atom x y
    let ⟨e⟩ ← expr a b
    return ⟨by rw [h,e]⟩
  | .emit a, .emit b => do
    let ⟨e⟩ ← expr a b
    return ⟨by rw [e]⟩
  | .finish a, .finish b => do
    let ⟨e⟩ ← expr a b
    return ⟨by rw [e]⟩
  | .countDown a, .countDown b => do
    let ⟨h⟩ ← atom a b
    return ⟨by rw [h]⟩
  | .update i x a p, .update j y b q => do
    let ⟨h⟩ ← atom x y
    let ⟨k⟩ ← atom p q
    let ⟨index⟩ ← expr i j
    let ⟨w⟩ ← expr a b
    return ⟨by rw [h,k,index,w]⟩
  | .stop, .stop => some ⟨rfl⟩
  | _, _ => none

private def test : (a b : Test) → Match a b
  | .cond a, .cond b => do
    let ⟨e⟩ ← expr a b
    return ⟨by rw [e]⟩
  | .probe i a x, .probe j b y => do
    let ⟨r⟩ ← atom i j
    let ⟨k⟩ ← atom x y
    let ⟨e⟩ ← expr a b
    return ⟨by rw [r,k,e]⟩
  | _, _ => none

/-- A replacement can have a different internal cost. The frame is
independent of the two store allowances left by earlier instructions. -/
private def Same {α β : Type} (p q : Prog Op α β) : Prop :=
  ∀ s k j, (p.run sem s k).1 = (q.run sem s j).1

private theorem Same.seq {α β γ} {p q : Prog Op α β} {x y : Prog Op β γ}
    (h : Same p q) (g : Same x y) : Same (.seq p x) (.seq q y) := by
  intro f k j
  simp only [Prog.run,Prog.thenRun]
  rw [h f k j]
  exact g _ _ _

private theorem Same.guard {p q : Prog Op Frame Frame} (h : Same p q) (flag : Bool) :
    Same (guardRunning flag p) (guardRunning flag q) := by
  intro f k j
  rw [guardRunning_run,guardRunning_run]
  split
  · rfl
  · exact h _ _ _

private theorem Same.loop {p q : Prog Op Frame Frame} (h : Same p q) (n : Nat) :
    Same (.loop n p) (.loop n q) := by
  intro f k j
  simp only [Prog.run]
  induction n generalizing f k j with
  | zero => rfl
  | succ n ih =>
    simp only [Prog.iter,Prog.thenRun]
    rw [h f k j]
    exact ih _ _ _

private def Equal (a b : Block) :=
  a.exits = b.exits ∧ ∀ rs, Same (a.code rs) (b.code rs)

/-- Share one budget across every query, including all nested calls and
the scalar expressions they use. The ordinary stream walk is unchanged. -/
private def same : (a b : Block) → Check (PLift (Equal a b))
  | .skip, .skip => return ⟨rfl,fun _ _ _ _ => rfl⟩
  | .step x, .step y => do
    let some ⟨h⟩ := action x y | failure
    return ⟨by subst y; exact ⟨rfl,fun _ _ _ _ => rfl⟩⟩
  | .call c, .call d => do
    if h : c.reader = d.reader ∧ c.dest = d.dest then
      let ⟨law⟩ ← Loan.Alpha.same c.func d.func c.args d.args
      return ⟨rfl,by
        intro rs f k j
        change c.apply rs f = d.apply rs f
        rw [ReadCall.apply,ReadCall.apply,h.1,h.2,law]⟩
    else failure
  | .seq x y, .seq a b => do
    let ⟨l⟩ ← same x a
    let ⟨r⟩ ← same y b
    return ⟨by simp [Block.exits,l.1,r.1],by
      intro rs
      rw [Block.code,Block.code,l.1]
      exact (l.2 rs).seq ((r.2 rs).guard _)⟩
  | .branch p x y, .branch q a b => do
    let some ⟨h⟩ := test p q | failure
    let ⟨l⟩ ← same x a
    let ⟨r⟩ ← same y b
    return ⟨by simp [Block.exits,l.1,r.1],by
      intro rs
      rw [Block.code,Block.code,h]
      apply Same.seq (fun _ _ _ => rfl)
      rintro (f | f) k j
      · exact l.2 rs f k j
      · exact r.2 rs f k j⟩
  | .scan p x, .scan q y => do
    let some ⟨h⟩ := scan p q | failure
    let ⟨r⟩ ← same x y
    return ⟨rfl,by
      intro rs
      rw [Block.code,Block.code,h,r.1]
      apply Same.seq (fun _ _ _ => rfl)
      apply Same.seq _ (fun _ _ _ => rfl)
      exact ((Same.seq (fun _ _ _ => rfl) (r.2 rs)).guard _).loop _⟩
  | _, _ => failure

def check? (a b : Func) : Option (PLift (a.readers = b.readers ∧ a.params = b.params ∧
    ∀ rs args, a.run rs args = b.run rs args)) := do
  let ⟨rd⟩ ← atom a.readers b.readers
  let ⟨words⟩ ← atom a.params b.params
  let (⟨h⟩,_) ← (same a.body b.body).run 32768
  return ⟨rd,words,by
    intro rs args
    simp only [Func.run,Func.pass,Func.start,rd,words,h.2 rs _ 0 0]⟩

end Lorenz.Stream.Identity
