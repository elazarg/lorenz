import Lorenz.Stream.Model

/-!
# Recognizing repeated measured passes

Two passes can emit identical words and incur different charges.
Compare the instructions, including tests and breaks, and the bindings
used to start the pass. A different published upper bound is harmless.
-/
namespace Lorenz.Stream.Measured
open Scalar

private abbrev Match {α : Type} (x y : α) := Option (PLift (x = y))

private def atom {α : Type} [DecidableEq α] (x y : α) : Match x y :=
  if h : x = y then some ⟨h⟩ else none

-- Resolved helpers can have the same spelling and different definitions.
private def expr : (x y : Expr) → Match x y
  | .lit x, .lit y => do
    let ⟨v⟩ ← atom x y
    return ⟨by rw [v]⟩
  | .var x, .var y => do
    let ⟨k⟩ ← atom x y
    return ⟨by rw [k]⟩
  | .unary u x, .unary v y => do
    let ⟨op⟩ ← atom u v
    let ⟨arg⟩ ← expr x y
    return ⟨by rw [op,arg]⟩
  | .bin u a b, .bin v x y => do
    let ⟨op⟩ ← atom u v
    let ⟨left⟩ ← expr a x
    let ⟨right⟩ ← expr b y
    return ⟨by rw [op,left,right]⟩
  | .select c a b, .select d x y => do
    let ⟨test⟩ ← expr c d
    let ⟨left⟩ ← expr a x
    let ⟨right⟩ ← expr b y
    return ⟨by rw [test,left,right]⟩
  | _, _ => none

private def arguments : (xs ys : List Expr) → Match xs ys
  | [], [] => some ⟨rfl⟩
  | x::xs, y::ys => do
    let ⟨arg⟩ ← expr x y
    let ⟨rest⟩ ← arguments xs ys
    return ⟨by rw [arg,rest]⟩
  | _, _ => none

private def block : (a b : Block) → Match a b
  | .skip, .skip | .step .stop, .step .stop => some ⟨rfl⟩
  | .step (.assign i x), .step (.assign j y) => do
    let ⟨key⟩ ← atom i j
    let ⟨rhs⟩ ← expr x y
    return ⟨by rw [key,rhs]⟩
  | .step (.emit x), .step (.emit y) => do
    let ⟨value⟩ ← expr x y
    return ⟨by rw [value]⟩
  | .seq a b, .seq x y => do
    let ⟨first⟩ ← block a x
    let ⟨second⟩ ← block b y
    return ⟨by rw [first,second]⟩
  | .branch (.cond c) a b, .branch (.cond d) x y => do
    let ⟨test⟩ ← expr c d
    let ⟨yes⟩ ← block a x
    let ⟨no⟩ ← block b y
    return ⟨by rw [test,yes,no]⟩
  | .scan (.each 0 i) a, .scan (.each 0 j) b => do
    let ⟨key⟩ ← atom i j
    let ⟨body⟩ ← block a b
    return ⟨by rw [key,body]⟩
  | .scan (.times m) a, .scan (.times n) b => do
    let ⟨count⟩ ← atom m n
    let ⟨body⟩ ← block a b
    return ⟨by rw [count,body]⟩
  | _, _ => none

def sameArgs (xs ys : List Expr) : Bool := (arguments xs ys).isSome

theorem sameArgs_eq {xs ys : List Expr} (h : sameArgs xs ys) : xs = ys :=
  ((arguments xs ys).get h).down

theorem sameArgs_ok {xs ys : List Expr} (h : sameArgs xs ys) (v : Env) :
    xs.map (·.eval v) = ys.map (·.eval v) := by rw [sameArgs_eq h]

def samePass (f g : Func) : Bool :=
  f.readers == g.readers && f.params == g.params && (block f.body g.body).isSome

theorem samePass_parts {f g : Func} (h : samePass f g) :
    f.readers = g.readers ∧ f.params = g.params ∧ f.body = g.body := by
  simp only [samePass,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,((block f.body g.body).get h.2).down⟩

theorem samePass_ok {f g : Func} (h : samePass f g) (rs : Readers) (args : List Word) :
    f.pass rs args = g.pass rs args := by
  obtain ⟨readers,params,body⟩ := samePass_parts h
  simp only [Func.pass,Func.start,readers,params,body]

end Lorenz.Stream.Measured
