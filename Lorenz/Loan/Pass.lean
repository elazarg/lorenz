import Lorenz.Loan.Each
import Lorenz.Stream.Fold
import Lorenz.Stream.Append

/-!
# The register computation in a mutable visit

A forward visit which changes only registers has the same transition in
a loan and a stream. In particular a branch may affect a later visit.
The loan writes the final binder back in place. The stream can send it to
a fresh output instead. The untouched suffix is then an immutable reader.
-/
namespace Lorenz.Loan
open Scalar

inductive Edit where
  | skip
  | assign (key : String) (e : Expr)
  | seq (first second : Edit)
  | branch (test : Expr) (yes no : Edit)

namespace Edit

def apply (env : Env) : Edit → Env
  | .skip => env
  | .assign key e => put env key (e.eval env)
  | .seq a b => b.apply (a.apply env)
  | .branch e a b => if e.eval env != 0 then a.apply env else b.apply env

def loan : Edit → Block
  | .skip => .skip
  | .assign key e => .act (.assign key e)
  | .seq a b => .seq a.loan b.loan
  | .branch e a b => .branch (.word e) a.loan b.loan

def stream : Edit → Stream.Block
  | .skip => .skip
  | .assign key e => .step (.assign key e)
  | .seq a b => .seq a.stream b.stream
  | .branch e a b => .branch (.cond e) a.stream b.stream

/-- Recover the original body as evidence. In particular an early exit
cannot be mistaken for a complete pass and silently drop the suffix. -/
def read? : (b : Block) → Option {edit : Edit // edit.loan = b}
  | .skip => some ⟨.skip,rfl⟩
  | .act (.assign key e) => some ⟨.assign key e,rfl⟩
  | .seq a b => do
    let ⟨x,h⟩ ← read? a
    let ⟨y,k⟩ ← read? b
    return ⟨.seq x y, by rw [loan,h,k]⟩
  | .branch (.word e) a b => do
    let ⟨x,h⟩ ← read? a
    let ⟨y,k⟩ ← read? b
    return ⟨.branch e x y, by rw [loan,h,k]⟩
  | _ => none

theorem noBreak (e : Edit) : e.stream.exits = false := by
  induction e <;> simp_all [stream,Stream.Block.exits]

theorem appends (e : Edit) : e.stream.appends = true := by
  induction e <;> simp_all [stream,Stream.Block.appends]

theorem loan_put {n} (s : State n) (key : String) (x : Word) :
    (s.put key x).env = put s.env key x := by
  funext y
  by_cases h : y = key
  · simp [State.put, State.env, put, h]
  · simp [State.put, State.env, put, Std.HashMap.getD_insert, h, Ne.symm h]

theorem frame_put (s : Stream.Frame) (key : String) (x : Word) :
    (s.write key x).env = put s.env key x := by
  funext y
  exact s.env_write key y x

theorem loan_apply (e : Edit) {n} (s : State n) (k : Nat) (live : s.flow = .active) :
    let t := ((e.loan.compile n n).run sem s k).1
    t.flow = .active ∧ t.span = s.span ∧ t.cursor = s.cursor ∧ t.data = s.data ∧
    t.env = e.apply s.env := by
  induction e generalizing s k with
  | skip => exact ⟨live,rfl,rfl,rfl,rfl⟩
  | assign key a => exact ⟨live,rfl,rfl,rfl,loan_put s key (a.eval s.env)⟩
  | seq a b ha hb =>
    let p := (a.loan.compile n n).run sem s k
    obtain ⟨l,w,c,d,v⟩ := ha s k live
    change p.1.flow = .active at l
    obtain ⟨l',w',c',d',v'⟩ := hb p.1 (p.2.cells.remaining k) l
    have eq : (((a.seq b).loan.compile n n).run sem s k).1 =
        ((b.loan.compile n n).run sem p.1 (p.2.cells.remaining k)).1 := by
      simp only [loan, Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem,
        show (((a.loan.compileFor n (fun _ => n)).run sem s k).1.flow) = .active from l,
        BEq.rfl, ite_true, Sum.elim]
      rfl
    rw [eq]
    exact ⟨l', w'.trans w, c'.trans c, d'.trans d, v'.trans (congrArg b.apply v)⟩
  | branch e a b ha hb =>
    simp only [loan, Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem, State.test, apply]
    split
    · exact ha s _ live
    · exact hb s _ live

theorem stream_apply (e : Edit) (rs : Stream.Readers) (f : Stream.Frame) (k : Nat) :
    let t := ((e.stream.code rs).run Stream.sem f k).1
    t.env = e.apply f.env ∧ t.output = f.output ∧ t.cursors = f.cursors := by
  induction e generalizing f k with
  | skip => exact ⟨rfl,rfl,rfl⟩
  | assign key x => exact ⟨frame_put f key (x.eval f.env),rfl,rfl⟩
  | seq a b ha hb =>
    let p := (a.stream.code rs).run Stream.sem f k
    obtain ⟨v,o,c⟩ := ha f k
    obtain ⟨v',o',c'⟩ := hb p.1 (p.2.cells.remaining k)
    simp only [stream, Stream.Block.code, noBreak, Stream.guardRunning, Bool.false_eq_true,
      ite_false, Prog.run, Prog.thenRun]
    exact ⟨v'.trans (congrArg b.apply v),o'.trans o,c'.trans c⟩
  | branch e a b ha hb =>
    simp only [stream, Stream.Block.code, Prog.run, Prog.thenRun, Stream.sem, Stream.Test.choose, apply]
    split
    · exact ha f _
    · exact hb f _

def stepBy (e : Edit) (key : String) (result : Expr) (env : Env) (x : Word) : Word × Env :=
  let next := e.apply (put env key x)
  (result.eval next,next)

/-- A loan writes back the last value of the loop variable. -/
def step (e : Edit) (key : String) := e.stepBy key (.var key)

theorem visit (e : Edit) (key : String) :
    Each.Visit key e.loan (e.step key) Eq := by
  intro n s env x k active inv
  subst env
  obtain ⟨a,b,c,d,v⟩ := e.loan_apply (s.put key x) k active
  rw [loan_put] at v
  exact ⟨a,b,c,d,congrFun v key,v⟩

def send (e : Edit) (result : Expr) : Stream.Block :=
  .seq e.stream (.step (.emit result))

def pass (e : Edit) (key : String) := Stream.Block.scan (.each 0 key) (e.send (.var key))

private def collect (e : Edit) (key : String) (result : Expr) (r : Env × List Word) (x : Word) :
    Env × List Word :=
  let (w,t) := e.stepBy key result r.1 x
  (t, w :: r.2)

private theorem collect_eq (e : Edit) (key : String) (result : Expr) (xs : List Word) (env : Env) (out : List Word) :
    (xs.foldl (e.collect key result) (env,out)).2.reverse =
    out.reverse ++ Each.scan (e.stepBy key result) env xs := by
  induction xs generalizing env out with
  | nil => simp [Each.scan]
  | cons x xs ih =>
    simp only [List.foldl_cons, collect, Each.scan]
    rw [ih]
    simp

private theorem transition (e : Edit) (key : String) (result : Expr) (rs : Stream.Readers) :
    Stream.Fold.Implements rs key (e.send result) Prod.mk (e.collect key result) := by
  intro f x k
  obtain ⟨v,o,c⟩ := e.stream_apply rs (f.write key x) k
  rw [frame_put] at v
  simp only [send, Stream.Block.code, noBreak, Stream.guardRunning, Bool.false_eq_true,
    ite_false, Prog.run, Prog.thenRun, Stream.sem, Stream.Act.apply, Stream.Fold.observe,
    Stream.Fold.output_push, Stream.Fold.env_mk, v,o,c,Stream.Fold.output_write,
    Stream.Fold.cursors_write,collect,stepBy]
  exact ⟨trivial,trivial⟩

theorem runBy (e : Edit) (key : String) (result : Expr) (xs : List Word) (f : Stream.Frame) (k : Nat) :
    (((Stream.Block.scan (.each 0 key) (e.send result)).code [xs]).run Stream.sem f k).1.output.reverse =
      f.output.reverse ++ Each.scan (e.stepBy key result) f.env xs := by
  have eq := Stream.Fold.scanned (e.transition key result [xs])
    (by simp [send,Stream.Block.exits,noBreak]) 0 f k
  exact (congrArg (fun p : Env × List Word => p.2.reverse) eq).trans
    (e.collect_eq key result xs f.env f.output)

theorem run (e : Edit) (key : String) (xs : List Word) (f : Stream.Frame) (k : Nat) :
    (((e.pass key).code [xs]).run Stream.sem f k).1.output.reverse =
      f.output.reverse ++ Each.scan (e.step key) f.env xs :=
  e.runBy key (.var key) xs f k

theorem work (e : Edit) (n : Nat) :
    (e.stream.bound true).eval n = e.loan.bound.eval n := by
  induction e with
  | skip => simp [stream, Stream.Block.bound, Stream.Formula.eval, Stream.Formula.lit]; rfl
  | assign key x =>
    simp [stream, Stream.Block.bound, Stream.Formula.eval, Stream.Formula.lit]
    rfl
  | seq a b ha hb =>
    simp [stream, Stream.Block.bound, Stream.Formula.eval,ha,hb,loan,Block.bound_seq]
  | branch t a b ha hb =>
    simp [stream, Stream.Block.bound, Stream.Formula.eval, Stream.Formula.lit,ha,hb,
      loan, Block.bound_branch, Bound.eval]
    rfl

theorem noEmit (e : Edit) (n : Nat) : (e.stream.bound false).eval n = 0 := by
  induction e <;> simp_all [stream, Stream.Block.bound, Stream.Act.count,
    Stream.Formula.eval, Stream.Formula.lit]

theorem pass_work (e : Edit) (key : String) (n : Nat) :
    ((e.pass key).bound true).bound.eval n =
      (Block.loop (Each.loop key) e.loan).bound.eval n + 2*n := by
  have shape : (Block.loop (Each.loop key) e.loan).bound =
      .add (.mul ((Bound.lit 1).plus e.loan.bound) .size) (.lit 1) := rfl
  rw [shape,Stream.Formula.bound_eval]
  simp only [pass,send,Stream.Block.bound,Stream.Scan.bound,Stream.Scan.factor,Stream.Scan.stepCost,
    Stream.Formula.lit, Stream.Formula.eval, ite_true, work, Bound.eval, Bound.eval_plus,
    Stream.Act.cost, Expr.cost]
  simp [Nat.mul_add, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]

theorem pass_width (e : Edit) (key : String) (n : Nat) :
    ((e.pass key).bound false).bound.eval n = n := by
  simp [pass,send,Stream.Formula.bound_eval,Stream.Block.bound,Stream.Scan.bound,
    Stream.Scan.factor, Stream.Formula.lit, Stream.Formula.eval, noEmit, Stream.Act.count]

end Edit
end Lorenz.Loan
