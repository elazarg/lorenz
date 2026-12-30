import Lorenz.Stream.Model

/-!
# Reusing an unchanged stage

Relinking rebuilds all the visible definitions. A stage with a complicated
body may be identical in both builds. Compare the resolved trees directly
when they contain only primitives. A helper's name alone cannot witness
equality of its implementation.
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

private def same : (a b : Block) → Match a b
  | .skip, .skip => some ⟨rfl⟩
  | .step x, .step y => do
    let ⟨h⟩ ← action x y
    return ⟨by rw [h]⟩
  | .seq x y, .seq a b => do
    let ⟨l⟩ ← same x a
    let ⟨r⟩ ← same y b
    return ⟨by rw [l,r]⟩
  | .branch p x y, .branch q a b => do
    let ⟨h⟩ ← test p q
    let ⟨l⟩ ← same x a
    let ⟨r⟩ ← same y b
    return ⟨by rw [h,l,r]⟩
  | .scan p x, .scan q y => do
    let ⟨h⟩ ← scan p q
    let ⟨r⟩ ← same x y
    return ⟨by rw [h,r]⟩
  | _, _ => none

def check? (a b : Func) : Option (PLift (a.readers = b.readers ∧ a.params = b.params ∧
    ∀ rs args, a.run rs args = b.run rs args)) := do
  let ⟨rd⟩ ← atom a.readers b.readers
  let ⟨words⟩ ← atom a.params b.params
  let ⟨h⟩ ← same a.body b.body
  return ⟨rd,words,by intros; simp only [Func.run,Func.pass,Func.start,h,rd,words]⟩

end Lorenz.Stream.Identity
