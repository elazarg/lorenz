import Lorenz.Stream.Formula
import Lorenz.Stream.Sink
import Lorenz.Scalar

/-! A stream is a pure, bounded visit over immutable readers. The same program
computes the planned output and the words written after admission. -/
namespace Lorenz.Stream
open Scalar

abbrev Readers := List (List Word)

private def readAt (rs : Readers) (i : Nat) : List Word := rs[i]?.getD []

private theorem length_readAt (rs : Readers) (i n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) : (readAt rs i).length ≤ n := by
  unfold readAt
  cases he : rs[i]? with
  | none => exact Nat.zero_le _
  | some xs => exact h xs (List.mem_of_getElem? he)

/-- A separate cursor for each lexical scan. The output stack is reversed. -/
structure Frame where
  vars : List (String × Word)
  sink : Sink := .empty
  cursors : List (List Word × List Word) := []
  stopped : Bool := false

def Frame.output (f : Frame) : List Word := f.sink.data

def Frame.env (f : Frame) : Env := fun name => (f.vars.lookup name).getD 0

def Frame.write (f : Frame) (name : String) (x : Word) : Frame :=
  { f with vars := (name,x) :: f.vars.filter (·.1 != name) }

theorem Frame.env_write (f : Frame) (key name : String) (x : Word) :
    (f.write key x).env name = if name = key then x else f.env name := by
  by_cases same : name = key
  · simp [same, Frame.env, Frame.write]
  have neq : (name == key) = false := beq_eq_false_iff_ne.mpr same
  have keep (vars : List (String × Word)) :
      (vars.filter (·.1 != key)).lookup name = vars.lookup name := by
    induction vars with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      by_cases identical : a = key
      · simp [identical, neq, ih, List.lookup]
      · simp [identical, ih, List.lookup]
  simp [Frame.write, Frame.env, List.lookup, same, neq, keep]

inductive Scan where
  | each (i : Nat) (x : String)
  | zip (i j : Nat) (x y : String)
  | merge (i j : Nat) (x y : String) (prefer : Expr) (item : String)

def Scan.inputs (rs : Readers) : Scan → List Word × List Word
  | .each i _ => (readAt rs i, [])
  | .zip i j .. | .merge i j .. => (readAt rs i, readAt rs j)

/-- Zip stops on the shorter input. Merge always consumes exactly one head. -/
def Scan.visits (rs : Readers) : Scan → Nat
  | .each i _ => (readAt rs i).length
  | .zip i j .. => min (readAt rs i).length (readAt rs j).length
  | .merge i j .. => (readAt rs i).length + (readAt rs j).length

def Scan.factor : Scan → Nat
  | .merge .. => 2
  | _ => 1

theorem Scan.visits_le (scan : Scan) (rs : Readers) (n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) : scan.visits rs ≤ scan.factor * n := by
  have bounded := fun i => length_readAt rs i n h
  cases scan with
  | each i _ => simpa [visits, factor] using bounded i
  | zip i j _ _ =>
    simpa [visits, factor] using
      Nat.le_trans (Nat.min_le_left (readAt rs i).length (readAt rs j).length) (bounded i)
  | merge i j _ _ _ _ => simpa [visits, factor, Nat.two_mul] using Nat.add_le_add (bounded i) (bounded j)

def Scan.advance (scan : Scan) (f : Frame) : Frame := Id.run do
  let (l,r) :: rest := f.cursors | return f
  let next := fun a b => { f with cursors := (a,b) :: rest }
  match scan with
  | .each _ x => return (next l.tail []).write x (l.headD 0)
  | .zip _ _ x y => return ((next l.tail r.tail).write x (l.headD 0)).write y (r.headD 0)
  | .merge _ _ x y prefer item =>
    let compare := ((f.write x (l.headD 0)).write y (r.headD 0)).env
    if r.isEmpty || (!l.isEmpty && prefer.eval compare != 0) then
      return (next l.tail r).write item (l.headD 0)
    else
      return (next l r.tail).write item (r.headD 0)

def Scan.stepCost : Scan → Nat
  | .each .. => 1
  | .zip .. => 2
  | .merge _ _ _ _ prefer _ => 2 + prefer.cost

inductive Act where
  | assign (key : String) (e : Expr)
  | emit (e : Expr)
  | finish (e : Expr)
  | enter (inputs : List Word × List Word)
  | advance (scan : Scan)
  | leave
  | stop

def Act.apply (f : Frame) : Act → Frame
  | .assign key e => f.write key (e.eval f.env)
  | .emit e => { f with sink := f.sink.push (e.eval f.env) }
  | .finish e => { f with sink := f.sink.finish (e.eval f.env) }
  | .enter inputs => { f with cursors := inputs :: f.cursors }
  | .advance scan => scan.advance f
  | .leave => { f with cursors := f.cursors.tail, stopped := false }
  | .stop => { f with stopped := true }

def Act.cost : Act → Nat
  | .assign _ e | .emit e | .finish e => e.cost + 1
  | .enter .. | .stop => 1
  | .advance scan => scan.stepCost
  | .leave => 0

def Act.count : Act → Nat
  | .emit _ => 1
  | _ => 0

inductive Test where
  | running
  | cond (e : Expr)
  | probe (i : Nat) (e : Expr) (key : String)

def Test.choose (rs : Readers) (f : Frame) : Test → Sum Frame Frame
  | .running => if !f.stopped then .inl f else .inr f
  | .cond e => if e.eval f.env != 0 then .inl f else .inr f
  | .probe i e key =>
    match (readAt rs i)[(e.eval f.env).toNat]? with
    | some x => .inl (f.write key x)
    | none => .inr f

def Test.cost : Test → Nat
  | .running => 0
  | .cond e => WordCode.guardCost e e.cost
  | .probe _ e _ => e.cost + 2

inductive Op : Type → Type → Type where
  | step (a : Act) : Op Frame Frame
  | test (rs : Readers) (g : Test) : Op Frame (Sum Frame Frame)

def sem : Sem Op
  | _, _, .step a, f, _ => (a.apply f, .tick a.cost)
  | _, _, .test rs g, f, _ => (g.choose rs f, .tick g.cost)

inductive Block where
  | skip
  | step (a : Act)
  | seq (a b : Block)
  | branch (g : Test) (yes no : Block)
  | scan (source : Scan) (body : Block)

/-- Count block nodes up to a limit before trying optional static analyses. -/
def Block.spend : Block → Nat → Option Nat
  | _, 0 => none
  | .seq a b, n+1 | .branch _ a b, n+1 => (Block.spend a n).bind (Block.spend b)
  | .scan _ a, n+1 => Block.spend a n
  | _, n+1 => some n

/-- A scan consumes its own breaks. Only a break aimed at an enclosing
scan needs a guard on the continuation of this block. -/
def Block.exits : Block → Bool
  | .step .stop => true
  | .seq a b | .branch _ a b => a.exits || b.exits
  | .skip | .step _ | .scan .. => false

/-- Keep the original program when the preceding block cannot break. -/
def guardRunning (exits : Bool) (p : Prog Op Frame Frame) : Prog Op Frame Frame :=
  if exits then .seq (.prim (.test [] .running)) (.branch p .skip) else p

theorem guardRunning_run (exits : Bool) (p : Prog Op Frame Frame) (f : Frame) (k : Nat) :
    (guardRunning exits p).run sem f k =
      if exits && f.stopped then (f, .zero) else p.run sem f k := by
  cases exits
  · rfl
  cases h : f.stopped <;>
    simp [guardRunning, Prog.run, Prog.thenRun, sem, Test.choose, Test.cost, h,
      show Usage.zero.cells.remaining k = k from rfl]

/-- After a break, all remaining visits preserve the frame and cost zero,
including the advance that would otherwise consume the next input. -/
theorem iter_stopped {exits : Bool} {f : Frame} (enabled : exits = true)
    (halt : f.stopped = true) (p : Prog Op Frame Frame) (n k : Nat) :
    Prog.iter ((guardRunning exits p).run sem) n f k = (f, .zero) := by
  apply Meter.iter_inactive
  intro s
  simp [guardRunning_run, enabled, halt]

def Block.code (rs : Readers) : Block → Prog Op Frame Frame
  | .skip => .skip
  | .step a => .prim (.step a)
  | .seq a b => .seq (code rs a) (guardRunning a.exits (code rs b))
  | .branch g yes no => .seq (.prim (.test rs g)) (.branch (code rs yes) (code rs no))
  | .scan s body =>
    .seq (.prim (.step (.enter (s.inputs rs))))
      (.seq (.loop (s.visits rs)
        (guardRunning body.exits (.seq (.prim (.step (.advance s))) (code rs body))))
        (.prim (.step .leave)))

def Block.bound (work : Bool) : Block → Formula
  | .skip => .lit 0
  | .step a => .lit (if work then a.cost else a.count)
  | .seq a b => .add (bound work a) (bound work b)
  | .branch g yes no => .add (.lit (if work then g.cost else 0))
      (.worst (bound work yes) (bound work no))
  | .scan s body => .add (.lit (if work then 1 else 0))
      (.visits s.factor (.add (.lit (if work then s.stepCost else 0)) (bound work body)))

def Frame.start (readers params : List String) (rs : Readers) (args : List Word) : Frame :=
  let sizes := (readers.zip rs).map fun (key,xs) => ("len(" ++ key ++ ")", BitVec.ofNat 32 xs.length)
  { vars := params.zip args ++ sizes }

/-- `phi[u]` is saved capacity when the tracked word `key` equals `u` at a
visit boundary. Each visit adds `rate` slots. For a pair decoder the table
`[0, 4]` with rate four saves four slots while waiting for the second word. -/
structure Width.Cert where
  key : String
  phi : List Nat
  rate : Nat
  deriving Repr

inductive Width.Reason where
  | table (cert : Width.Cert)
  | prefix (peaks : List Nat) (rate : Nat)
  deriving Repr

/-- A width must cover the highest scratch position on every run.
Publish a looser ceiling through the same quote used for step budgets.
Keep the independently checked estimate for price reports. -/
structure Width (readers params : List String) (body : Block) where
  inferred : Loan.Bound
  valid : ∀ rs args n, (∀ xs ∈ rs, xs.length ≤ n) →
    ((body.code rs).run sem (Frame.start readers params rs args) 0).1.sink.high ≤ inferred.eval n
  quote : Loan.Quote inferred
  witness : Option Width.Reason := none

def Width.bill {rs ps b} (w : Width rs ps b) := w.quote.bill

def Width.publish {rs ps b} (w : Width rs ps b) (target : Loan.Bound)
    (ok : w.bill.fits target = true) : Width rs ps b :=
  { w with quote := w.quote.publish target ok }

structure Func where
  name : String
  target : String
  readers : List String
  params : List String
  returnsWord : Bool
  body : Block
  work : Loan.Quote (body.bound true).bound
  output : Width readers params body

def Func.start (f : Func) := Frame.start f.readers f.params

def Func.pass (f : Func) (rs : Readers) (args : List Word) : Frame × Usage :=
  (f.body.code rs).run sem (f.start rs args) 0

def Func.run (f : Func) (rs : Readers) (args : List Word) : List Word × Word :=
  let result := (f.pass rs args).1
  (result.output.reverse, result.env "$result")

def Func.cost (f : Func) (n : Nat) := f.work.bill.eval n

def Func.width (f : Func) (n : Nat) := f.output.bill.eval n

theorem Func.mono (f : Func) {n m : Nat} (h : n ≤ m) : f.cost n ≤ f.cost m :=
  Loan.Bound.mono _ h

theorem Func.width_mono (f : Func) {n m : Nat} (h : n ≤ m) : f.width n ≤ f.width m :=
  Loan.Bound.mono _ h

end Lorenz.Stream
