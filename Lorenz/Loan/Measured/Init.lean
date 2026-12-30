import Lorenz.Loan.Measured.Names
import Lorenz.Loan.Start
import Lorenz.Stream.Append
import Lorenz.Stream.Until

/-!
# Initial registers for a measured loan

The loan sees the reader followed by a fixed suffix. Its scalar arguments
are evaluated in the caller's environment, outside the loan registers.
-/
namespace Lorenz.Loan.Measured
open Scalar Stream.Fold

def safeName (k : String) : Bool := k != tally && !(slot "").toList.isPrefixOf k.toList

@[simp] theorem safeName_slot (j : String) : safeName (slot j) = false := by
  simp [safeName,slot]

@[simp] theorem safeName_tally : safeName tally = false := by simp [safeName]

theorem safeName_ne_slot {k : String} (h : safeName k) (j : String) : k ≠ slot j := by
  intro eq
  simp [eq] at h

theorem safeName_ne_tally {k : String} (h : safeName k) : k ≠ tally := by
  intro eq
  simp [eq] at h

def Safe : Expr → Bool
  | .lit _ => true
  | .var k => safeName k
  | .unary _ x => Safe x
  | .bin _ x y => Safe x && Safe y
  | .select t x y => Safe t && Safe x && Safe y
  | .call .. => false

theorem safe_eval {e : Expr} {a b : Env} (h : Safe e)
    (same : ∀ k, safeName k → a k = b k) : e.eval a = e.eval b := by
  cases e with
  | lit => rfl
  | var k => exact same k h
  | unary op x => exact congrArg op.eval (safe_eval (e := x) h same)
  | bin op x y =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    change op.eval (x.eval a) (y.eval a) = op.eval (x.eval b) (y.eval b)
    rw [safe_eval (e := x) hx same,safe_eval (e := y) hy same]
  | select t x y =>
    simp only [Safe,Bool.and_eq_true] at h
    change (if t.eval a != 0 then x.eval a else y.eval a) =
      (if t.eval b != 0 then x.eval b else y.eval b)
    rw [safe_eval (e := t) h.1.1 same,safe_eval (e := x) h.1.2 same,safe_eval (e := y) h.2 same]
  | call => contradiction

-- Write from right to left to match the first binding selected by lookup.
private def load : List (String × Expr) → Stream.Block
  | [] => .skip
  | (k,e)::rest => .seq (load rest) (.step (.assign (slot k) e))

private theorem load_shape (bs : List (String × Expr)) :
    (load bs).appends = true ∧ (load bs).exits = false := by
  induction bs <;> simp_all [load,Stream.Block.appends,Stream.Block.exits]

private theorem load_exec (rs : Stream.Readers) (bs : List (String × Expr))
    (frame : Stream.Frame) (empty : fetch frame.env = fun _ => 0)
    (safe : ∀ p ∈ bs, Safe p.2) :
    let t := exec rs (load bs) frame
    fetch t.env = (fun k => ((bs.map (Prod.map id (·.eval frame.env))).lookup k).getD 0) ∧
    t.output = frame.output ∧ ∀ k, (∀ j, k ≠ slot j) → t.env k = frame.env k := by
  induction bs with
  | nil => exact ⟨empty,rfl,fun _ _ => rfl⟩
  | cons p bs ih =>
    obtain ⟨key,e⟩ := p
    obtain ⟨vals,out,keep⟩ := ih (fun q mem => safe q (List.mem_cons_of_mem _ mem))
    have eq := safe_eval (e := e) (safe _ (List.mem_cons_self ..))
      (fun k h => keep k (safeName_ne_slot h))
    simp only [load,exec_seq,(load_shape bs).2,Bool.false_and,Bool.false_eq_true,ite_false,
      exec_step,Stream.Act.apply,eq,output_write,out,true_and]
    constructor
    · funext k
      simp only [fetch,Stream.Frame.env_write,slot_inj,List.map_cons,Prod.map_apply,id_eq,
        List.lookup_cons]
      by_cases h : k = key
      · simp [h]
      · simp only [h,ite_false,beq_eq_false_iff_ne.mpr h]
        exact congrFun vals k
    · intro k h
      rw [Stream.Frame.env_write,ite_eq_right (h key),keep k h]

private def lengthExpr (tail : List Word) : Expr :=
  .bin .add (.var "len(input)") (.lit (BitVec.ofNat 32 tail.length))

def init (f : Loan.Func) (tail : List Word) (args : List Expr) : Stream.Block :=
  load (f.params.zip args ++ [("len(" ++ f.target ++ ")",lengthExpr tail)])

theorem init_appends (f : Loan.Func) (tail : List Word) (args : List Expr) :
    (init f tail args).appends = true := (load_shape _).1

theorem init_exits (f : Loan.Func) (tail : List Word) (args : List Expr) :
    (init f tail args).exits = false := (load_shape _).2

theorem init_exec (f : Loan.Func) (tail : List Word) (args : List Expr) (xs : List Word)
    (frame : Stream.Frame) (empty : fetch frame.env = fun _ => 0)
    (len : frame.env "len(input)" = BitVec.ofNat 32 xs.length)
    (safe : ∀ e ∈ args, Safe e)
    (distinct : (("len(" ++ f.target ++ ")") :: f.params).Nodup) :
    let t := exec [xs] (init f tail args) frame
    fetch t.env = (f.initial (xs ++ tail) [] (args.map (·.eval frame.env))).env ∧
    t.output = frame.output ∧ ∀ k, (∀ j, k ≠ slot j) → t.env k = frame.env k := by
  have valid : ∀ p ∈ f.params.zip args ++ [("len(" ++ f.target ++ ")",lengthExpr tail)],
      Safe p.2 := by
    intro p mem
    rcases List.mem_append.mp mem with member | last
    · exact safe _ (List.of_mem_zip member).2
    · obtain rfl := List.mem_singleton.mp last
      change (safeName "len(input)" && true) = true
      decide
  obtain ⟨vals,out,keep⟩ := load_exec [xs] _ frame empty valid
  refine ⟨?_,out,keep⟩
  have size : (lengthExpr tail).eval frame.env = BitVec.ofNat 32 (xs ++ tail).length := by
    simp [lengthExpr,Expr.eval,Expr.run,Bin.eval,len,BitVec.ofNat_add]
  rw [init,vals,f.start_env _ _ distinct]
  simp [Stream.Frame.start,List.zip_map_right,size]
  rfl

end Lorenz.Loan.Measured
