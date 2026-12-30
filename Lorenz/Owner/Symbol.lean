import Lorenz.Owner.Plan
import Lorenz.Owner.Quantity

/-!
# Symbolic owners before and after a measured scan

Each path through an append-only procedure leaves the caller's dense
input intact. A run records its count and its repeated word. The
abstract product and sum follow the typed procedure's view exactly.
-/
namespace Lorenz.Owner
open Scalar

abbrev Runs := List (Quantity × Quantity)

def Runs.eval (rs : Runs) (v : Env) : List Word :=
  rs.flatMap fun (w,x) => List.replicate (w.eval v) (BitVec.ofNat 32 (x.eval v))

def Runs.size (n : Quantity) : Runs → Quantity
  | [] => n
  | (w,_)::rs => (size n rs).add w

theorem Runs.size_eval (n : Quantity) (rs : Runs) (v : Env) :
    (size n rs).eval v = n.eval v + (eval rs v).length := by
  induction rs with
  | nil => simp [size,eval]
  | cons p rs ih =>
    rcases p with ⟨w,x⟩
    simp only [size,Quantity.eval_add,ih,eval,List.flatMap_cons,List.length_append,
      List.length_replicate]
    omega

@[simp] theorem Runs.snoc (rs : Runs) (w x : Quantity) (v : Env) :
    eval (rs ++ [(w,x)]) v =
      eval rs v ++ List.replicate (w.eval v) (BitVec.ofNat 32 (x.eval v)) := by
  simp [eval]

/-- A scan replaces the initialized words and preserves their length.
A selected path must separately justify the replacement and its charge. -/
structure Rewrite where
  apply : List Word → List Word
  size : ∀ ws, (apply ws).length = ws.length
  /-- Words supplied to an allocating stream's prepaid write. -/
  read : Nat → Word := fun _ => 0
  /-- An untouched prefix kept by the caller throughout a second owner's scan. -/
  saved : Nat → Word := fun _ => 0

def Rewrite.keep : Rewrite := { apply := id, size := fun _ => rfl }

def Rewrite.output (μ : Rewrite) (v : Env) : List Word :=
  (List.range (v "$width").toNat).map μ.read

@[simp] theorem Rewrite.output_length (μ : Rewrite) (v : Env) :
    (μ.output v).length = (v "$width").toNat := by simp [output]

def Rewrite.prefix (μ : Rewrite) (n : Nat) : List Word := (List.range n).map μ.saved

@[simp] theorem Rewrite.prefix_length (μ : Rewrite) (n : Nat) :
    (μ.prefix n).length = n := by simp [Rewrite.prefix]

inductive Symbol where
  | atom (x : Quantity)
  | words (runs : Runs)
  | changed (tail : List Word)
  | empty
  | emitted
  | retained (length : Quantity) (extended : Bool)
  | pair (x y : Symbol)
  | inl (x : Symbol)
  | inr (x : Symbol)

namespace Symbol

def eval (xs : List Word) (v : Env) (a : Symbol) (μ : Rewrite := .keep) : Fact.Tree :=
  match a with
  | .atom x => .atom (x.eval v)
  | .words rs => .words (xs ++ Runs.eval rs v)
  | .changed tail => .words (μ.apply (xs ++ tail))
  | .empty => .words []
  | .emitted => .words (μ.output v)
  | .retained len extra => .words (if extra then μ.prefix (len.eval v) ++ μ.output v
      else μ.prefix (len.eval v))
  | .pair a b => .pair (eval xs v a μ) (eval xs v b μ)
  | .inl x => .inl (eval xs v x μ)
  | .inr x => .inr (eval xs v x μ)

def amount (n : Quantity) : Symbol → Quantity
  | .atom x => x
  | .words rs => Runs.size n rs
  | .changed tail => n.add (.lit tail.length)
  | .emitted => .read (.var "$width")
  | .retained len extra => if extra then len.add (.read (.var "$width")) else len
  | _ => .lit 0

def first : Symbol → Symbol
  | .pair a _ => a
  | _ => .atom (.lit 0)

def second : Symbol → Symbol
  | .pair _ b => b
  | _ => .atom (.lit 0)

variable {xs : List Word} {v : Env} {n : Quantity} {μ : Rewrite}

theorem amount_eval (len : n.eval v = xs.length) (a : Symbol) :
    (a.amount n).eval v = (a.eval xs v μ).get [] := by
  cases a <;> simp [amount,eval,Fact.Tree.get,Runs.size_eval,len,μ.size,Expr.eval,Expr.run]
  split <;> simp [Expr.eval,Expr.run]

private theorem first_get (a : Symbol) :
    (a.first.eval xs v μ).get [] = (a.eval xs v μ).get [.fst] := by
  cases a <;> rfl

private theorem second_get (a : Symbol) :
    (a.second.eval xs v μ).get [] = (a.eval xs v μ).get [.snd] := by
  cases a <;> rfl

abbrev Names := String → Quantity

def put (m : Names) (k : String) (x : Quantity) : Names :=
  fun key => if key = k then x else m key

def names (n : Quantity) : List (String × Static.Kind) → Symbol → Names
  | (key,k)::fs, .pair a b =>
    let m := names n fs b
    match k with
    | .word | .saved => put m key (a.amount n)
    | .buffer =>
      let sz := put m s!"len({key})" (a.second.amount n)
      put sz s!"{key}.spare" (a.first.amount n)
    | .pending => put m s!"{key}.width" (a.first.amount n)
    | .quota _ => put m s!"{key}.balance" (a.amount n)
    | _ => m
  | _, _ => fun _ => .lit 0

def values (m : Names) (v : Env) : Env :=
  fun k => BitVec.ofNat 32 ((m k).eval v)

theorem values_put (m : Names) (k : String) (x : Quantity) (v : Env) :
    values (put m k x) v = Scalar.put (values m v) k (BitVec.ofNat 32 (x.eval v)) := by
  funext j
  simp only [values,put,Scalar.put]
  split <;> rfl

theorem names_eval (len : n.eval v = xs.length) (fs : List (String × Static.Kind)) (a : Symbol) :
    values (names n fs a) v = Plan.env fs (a.eval xs v μ) := by
  induction fs generalizing a with
  | nil => funext j; simp [values,names,Plan.env]
  | cons f fs ih =>
    rcases f with ⟨k,t⟩
    cases a with
    | pair a b =>
      cases t <;> simp only [names,values_put,ih,amount_eval (μ := μ) len,first_get,second_get,
        eval, Plan.env]
    | _ => funext j; simp [values,names,Plan.env,eval]

end Symbol

end Lorenz.Owner
