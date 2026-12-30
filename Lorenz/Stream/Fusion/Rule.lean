import Lorenz.Stream.Fusion.Slots
import Lorenz.Stream.Precheck

/-!
# Rename a validation predicate onto the processing fields

A variable can denote the corresponding column or any slot unchanged
by both scans. All other reads fail the check. Each position is loaded
in full before a predicate is evaluated.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)

structure Rule where
  valid : String
  checked : List String
  fields : List String
  offsets : List String
  test : Expr
  work : Block

namespace Rule
variable (r : Rule)

def hidden := r.valid :: (r.offsets ++ r.checked ++ r.fields)
def privateSlots := r.hidden.filter (fun x => !r.fields.contains x)

def Stable (x : String) : Prop := x ∉ r.hidden ∧ r.work.preserves x

def Fixed (a b : Env) := ∀ x, r.Stable x → a x = b x

def Aligned (f g : Frame) (vs : List Word) : Prop :=
  vs.length = r.checked.length ∧ r.Fixed f.env g.env

def left (f : Frame) (vs : List Word) := (loadFields f r.checked vs).env
def right (g : Frame) (vs : List Word) := (loadFields g r.fields vs).env

def Adapts (x y : Expr) : Prop := ∀ f g vs, r.Aligned f g vs →
  x.eval (r.left f vs) = y.eval (r.right g vs)

private def field (i : String) : (xs ys : List String) → Check {j : String //
    ∀ f g vs, vs.length = xs.length →
      (loadFields f xs vs).env i = (loadFields g ys vs).env j}
  | x :: xs,y :: ys => do
    visit
    if first : i = x then
      if fresh : i ∉ xs ∧ y ∉ ys then
        return ⟨y,by
          rintro f g (_|⟨a,vs⟩) count
          · contradiction
          · rw [loadFields,loadFields,loadOther _ _ _ fresh.1,loadOther _ _ _ fresh.2]
            simp [Frame.env_write,first]⟩
      else failure
    else
      let ⟨j,read⟩ ← field i xs ys
      return ⟨j,by
        rintro f g (_|⟨a,vs⟩) count
        · contradiction
        · exact read (f.write x a) (g.write y a) vs (Nat.succ.inj count)⟩
  | _,_ => failure

/-- A preservation check can visit the entire control tree. Charge
each such check before walking it, even for repeated references. -/
private def reserve (n : Nat) : Check Unit := do
  let fuel ← get
  if n ≤ fuel then set (fuel-n) else failure

private def variableAt (cost : Nat) (i : String) :
    Check {y : Expr // r.Adapts (.var i) y} := do
  if inside : i ∈ r.checked then
    let ⟨j,eq⟩ ← field i r.checked r.fields
    return ⟨.var j,fun f g vs h => eq f g vs h.1⟩
  reserve cost
  if ok : i ∉ r.hidden ∧ r.work.preserves i then
    return ⟨.var i,by
      intro f g vs h
      have s := ok.1
      simp [hidden] at s
      change (loadFields f r.checked vs).env i = (loadFields g r.fields vs).env i
      rw [loadOther _ _ _ s.2.2.1,loadOther _ _ _ s.2.2.2]
      exact h.2 i ok⟩
  else failure

mutual

private def expr (cost : Nat) : (x : Expr) → Check {y : Expr // r.Adapts x y}
  | .lit v => return ⟨.lit v,fun _ _ _ _ => rfl⟩
  | .var i => variableAt r cost i
  | .unary op x => do
    visit
    let ⟨u,h⟩ ← expr cost x
    return ⟨.unary op u, fun f g vs a => congrArg op.eval (h f g vs a)⟩
  | .bin op x y => do
    visit
    let ⟨u,h⟩ ← expr cost x
    let ⟨v,k⟩ ← expr cost y
    return ⟨.bin op u v,fun f g vs a =>
      by have eq := congr (congrArg op.eval (h f g vs a)) (k f g vs a); exact eq⟩
  | .select c x y => do
    visit
    let ⟨t,p⟩ ← expr cost c
    let ⟨u,h⟩ ← expr cost x
    let ⟨v,k⟩ ← expr cost y
    return ⟨.select t u v,by
      intro f g vs a
      let e := r.left f vs
      change (if c.eval e != 0 then x.eval e else y.eval e) = _
      rw [p f g vs a,h f g vs a,k f g vs a]
      rfl⟩
  | .call fn xs => do
    visit
    let ⟨ys,h⟩ ← args cost xs
    return ⟨.call fn ys,fun f g vs a => congrArg (fun ws => (fn.run ws).1) (h f g vs a)⟩

private def args (cost : Nat) : (xs : Args) → Check {ys : Args //
    ∀ f g vs, r.Aligned f g vs → (xs.run (r.left f vs)).1 = (ys.run (r.right g vs)).1}
  | .nil => return ⟨.nil,fun _ _ _ _ => rfl⟩
  | .cons x xs => do
    visit
    let ⟨u,h⟩ ← expr cost x
    let ⟨us,k⟩ ← args cost xs
    return ⟨.cons u us,fun f g vs a =>
      by have eq := congr (congrArg List.cons (h f g vs a)) (k f g vs a); exact eq⟩
end

def adapt : Check {e : Expr // r.Adapts r.test e} := do
  let fuel ← get
  let some rest := r.work.spend fuel | failure
  set rest
  expr r (fuel-rest) r.test

end Rule

end Lorenz.Stream.Fusion
