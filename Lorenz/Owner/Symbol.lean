import Lorenz.Owner.Plan
import Lorenz.Owner.Quantity

/-!
# Symbolic owners retain the original prefix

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

inductive Symbol where
  | atom (x : Quantity)
  | words (runs : Runs)
  | pair (x y : Symbol)
  | inl (x : Symbol)
  | inr (x : Symbol)

namespace Symbol

def eval (xs : List Word) (v : Env) : Symbol → Fact.Tree
  | .atom x => .atom (x.eval v)
  | .words rs => .words (xs ++ Runs.eval rs v)
  | .pair a b => .pair (eval xs v a) (eval xs v b)
  | .inl x => .inl (eval xs v x)
  | .inr x => .inr (eval xs v x)

def amount (n : Quantity) : Symbol → Quantity
  | .atom x => x
  | .words rs => Runs.size n rs
  | _ => .lit 0

def first : Symbol → Symbol
  | .pair a _ => a
  | _ => .atom (.lit 0)

def second : Symbol → Symbol
  | .pair _ b => b
  | _ => .atom (.lit 0)

variable {xs : List Word} {v : Env} {n : Quantity}

theorem amount_eval (len : n.eval v = xs.length) (a : Symbol) :
    (a.amount n).eval v = (a.eval xs v).get [] := by
  cases a <;> simp [amount,eval,Fact.Tree.get,Runs.size_eval,len]

private theorem first_get (a : Symbol) :
    (a.first.eval xs v).get [] = (a.eval xs v).get [.fst] := by
  cases a <;> rfl

private theorem second_get (a : Symbol) :
    (a.second.eval xs v).get [] = (a.eval xs v).get [.snd] := by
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
    values (names n fs a) v = Plan.env fs (a.eval xs v) := by
  induction fs generalizing a with
  | nil => funext j; simp [values,names,Plan.env]
  | cons f fs ih =>
    rcases f with ⟨k,t⟩
    cases a with
    | pair a b =>
      cases t <;> simp only [names,values_put,ih,amount_eval len,first_get,second_get,
        eval, Plan.env]
    | _ => funext j; simp [values,names,Plan.env,eval]

end Symbol

end Lorenz.Owner
