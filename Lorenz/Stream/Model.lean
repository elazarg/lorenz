import Lorenz.Stream.Formula
import Lorenz.Loan.Program
import Lorenz.Stream.Rates
import Lorenz.Stream.Sink
import Lorenz.ScalarOp
import Lorenz.ScalarBound

/-! A stream is a pure, bounded visit over immutable readers. The same program
computes the planned output and the words written after admission. -/
namespace Lorenz.Stream
open Scalar

abbrev Readers := List (List Word)

def readAt (rs : Readers) (i : Nat) : List Word := rs[i]?.getD []

theorem length_readAt (rs : Readers) (i n : Nat)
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
  | times (n : Nat)
  | zip (i j : Nat) (x y : String)
  | merge (i j : Nat) (x y : String) (prefer : Expr) (item : String)
  /-- One visit per complete record. The body binds fields with indexed probes. -/
  | rows (reader stride : Nat)

def Scan.inputs (rs : Readers) : Scan → List Word × List Word
  | .times _ | .rows .. => ([],[])
  | .each i _ => (readAt rs i, [])
  | .zip i j .. | .merge i j .. => (readAt rs i, readAt rs j)

/-- Zip stops on the shorter input. Merge always consumes exactly one head. -/
def Scan.visits (rs : Readers) : Scan → Nat
  | .times n => n
  | .rows i d => (readAt rs i).length / d
  | .each i _ => (readAt rs i).length
  | .zip i j .. => min (readAt rs i).length (readAt rs j).length
  | .merge i j .. => (readAt rs i).length + (readAt rs j).length

/-- A zip can pair only the shorter prefix. A merge may consume every
item of both readers. A counted loop is independent of reader sizes. -/
def Scan.allowance (len : Nat → Nat) : Scan → Nat
  | .times n => n
  | .rows i d => len i / d
  | .each i _ => len i
  | .zip i j .. => min (len i) (len j)
  | .merge i j .. => len i + len j

theorem Scan.allowance_lengths (s : Scan) (rs : Readers) :
    s.allowance (fun i => (readAt rs i).length) = s.visits rs := by
  cases s <;> rfl

def Scan.factor : Scan → Nat
  | .merge .. => 2
  | _ => 1

/-- A fixed count remains available when all readers are empty. -/
def Scan.limit (n : Nat) (s : Scan) : Nat :=
  match s with
  | .times k => k
  | .rows _ d => n / d
  | _ => s.factor * n

/-- Keep the quotient intact inside products. A rescan that emits nothing
adds no scratch term to the surrounding visit. -/
private def rowBill (d : Nat) : Loan.Bound → Formula
  | .lit 0 => .lit 0
  | .lit 1 => .loan (.rows d)
  | b => .loan (.mul b (.rows d))

def Scan.bound (s : Scan) (each : Formula) : Formula :=
  match s with
  | .times k => .scale k each
  | .rows _ d => rowBill d each.bound
  | _ => .visits s.factor each

theorem Scan.bound_eval (s : Scan) (each : Formula) (n : Nat) :
    (s.bound each).eval n = s.limit n * each.eval n := by
  cases s with
  | rows _ d =>
    rw [bound, limit, ← Formula.bound_eval each n]
    unfold rowBill
    split <;> simp_all [Formula.lit, Formula.eval, Loan.Bound.eval, Nat.mul_comm]
  | _ => rfl

theorem Scan.allowance_const (s : Scan) (n : Nat) :
    s.allowance (fun _ => n) = s.limit n := by
  cases s <;> simp [allowance, limit, factor, Nat.two_mul]

theorem Scan.visits_allowance (s : Scan) (rs : Readers) (len : Nat → Nat)
    (h : ∀ i, (readAt rs i).length ≤ len i) : s.visits rs ≤ s.allowance len := by
  cases s with
  | times _ => exact Nat.le_refl _
  | rows i _ => exact Nat.div_le_div_right (h i)
  | each i _ => exact h i
  | zip i j _ _ =>
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) (h i),
      Nat.le_trans (Nat.min_le_right ..) (h j)⟩
  | merge i j _ _ _ _ => exact Nat.add_le_add (h i) (h j)

theorem Scan.visits_le (scan : Scan) (rs : Readers) (n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) : scan.visits rs ≤ scan.limit n := by
  rw [← Scan.allowance_const]
  exact scan.visits_allowance rs _ (fun i => length_readAt rs i n h)

def Scan.advance (scan : Scan) (f : Frame) : Frame := Id.run do
  let (l,r) :: rest := f.cursors | return f
  let next := fun a b => { f with cursors := (a,b) :: rest }
  match scan with
  | .times _ | .rows .. => return f
  | .each _ x => return (next l.tail []).write x (l.headD 0)
  | .zip _ _ x y => return ((next l.tail r.tail).write x (l.headD 0)).write y (r.headD 0)
  | .merge _ _ x y prefer item =>
    let compare := ((f.write x (l.headD 0)).write y (r.headD 0)).env
    if r.isEmpty || (!l.isEmpty && prefer.eval compare != 0) then
      return (next l.tail r).write item (l.headD 0)
    else
      return (next l r.tail).write item (r.headD 0)

@[simp] theorem Scan.advance_rows (i d : Nat) (f : Frame) : (Scan.rows i d).advance f = f := by
  unfold Scan.advance
  split <;> rfl

def Scan.stepCost : Scan → Nat
  | .each .. | .times .. | .rows .. => 1
  | .zip .. => 2
  | .merge _ _ _ _ prefer _ => 2 + prefer.cost

inductive Act where
  | assign (key : String) (e : Expr)
  | countDown (key : String)
  | emit (e : Expr)
  | finish (e : Expr)
  /-- The index is in delivery order. Only the current segment is writable. -/
  | update (index : Expr) (old : String) (value : Expr) (hit : String)
  | enter (inputs : List Word × List Word)
  | advance (scan : Scan)
  | leave
  | stop

def Act.apply (f : Frame) : Act → Frame
  | .assign key e => f.write key (e.eval f.env)
  | .countDown key => if f.env key = 0 then { f with stopped := true }
    else f.write key (f.env key - 1)
  | .emit e => { f with sink := f.sink.push (e.eval f.env) }
  | .finish e => { f with sink := f.sink.finish (e.eval f.env) }
  | .update index old value hit =>
    let i := (index.eval f.env).toNat
    match f.sink.pending? i with
    | none => f.write hit 0
    | some w =>
      let t := f.write old w
      { t with sink := f.sink.put i (value.eval t.env) }.write hit 1
  | .enter inputs => { f with cursors := inputs :: f.cursors }
  | .advance scan => scan.advance f
  | .leave => { f with cursors := f.cursors.tail, stopped := false }
  | .stop => { f with stopped := true }

def Act.cost : Act → Nat
  | .assign _ e | .emit e | .finish e => e.cost + 1
  | .update index _ value _ => index.cost + value.cost + 5
  | .enter .. | .stop | .countDown _ => 1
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

/-- A resolved loan runs on one immutable reader in a fresh lexical
scope. Only its word result comes back. Use the published price for the
whole call, including any calls the provider makes internally. -/
structure ReadCall where
  reader : Nat
  func : Loan.Func
  args : Args
  dest : String
  immutable : func.readOnly = true
  single : func.readers = []
  word : func.returnsWord = true

def ReadCall.bill (c : ReadCall) : Loan.Bound :=
  (.lit (c.args.cost + 1) : Loan.Bound).plus c.func.quote.bill

def ReadCall.cost (c : ReadCall) (rs : Readers) : Nat :=
  c.bill.eval (readAt rs c.reader).length

def ReadCall.apply (c : ReadCall) (rs : Readers) (f : Frame) : Frame :=
  f.write c.dest (c.func.run (readAt rs c.reader) [] (c.args.run f.env).1).2

/-- The reservation pays for evaluation of all arguments, dispatch,
and the execution certified by the linked provider. -/
theorem ReadCall.covered (c : ReadCall) (rs : Readers) (f : Frame) :
    ((Usage.tick (c.args.cost + 1)).seq
      (c.func.execute (readAt rs c.reader) [] (c.args.run f.env).1).2).Le (.tick (c.cost rs)) := by
  rw [cost, bill, Loan.Bound.eval_plus, ← Usage.tick_seq (Loan.Bound.eval _ (.lit _))]
  exact Usage.seq_mono (.refl _) (c.func.sound (readAt rs c.reader) [] (c.args.run f.env).1)

inductive Op : Type → Type → Type where
  | call (rs : Readers) (c : ReadCall) : Op Frame Frame
  | step (a : Act) : Op Frame Frame
  | test (rs : Readers) (g : Test) : Op Frame (Sum Frame Frame)

def sem : Sem Op
  | _, _, .call rs c, f, _ => (c.apply rs f, .tick (c.cost rs))
  | _, _, .step a, f, _ => (a.apply f, .tick a.cost)
  | _, _, .test rs g, f, _ => (g.choose rs f, .tick g.cost)

inductive Block where
  | skip
  | call (c : ReadCall)
  | step (a : Act)
  | seq (a b : Block)
  | branch (g : Test) (yes no : Block)
  | scan (source : Scan) (body : Block)

/-- A count is evaluated once. Each dynamic attempt spends a tick on the
private countdown and exits immediately on zero. The word bound is a
static ceiling, so a change to a variable in the body cannot extend or
shorten the requested count. A literal needs no private state. -/
def Block.repeatWord (key : String) (e : Expr) (body : Block) : Block :=
  match e with
  | .lit v => .scan (.times v.toNat) body
  | _ => .seq (.step (.assign key e))
      (.scan (.times (min e.upper Scalar.largest)) (.seq (.step (.countDown key)) body))

theorem repeat_limit (e : Expr) (env : Env) :
    (e.eval env).toNat ≤ min e.upper Scalar.largest :=
  Nat.le_min.mpr ⟨e.bounded env,word_le _⟩

/-- Count block nodes up to a limit before trying optional static analyses. -/
def Block.spend : Block → Nat → Option Nat
  | _, 0 => none
  | .seq a b, n+1 | .branch _ a b, n+1 => (Block.spend a n).bind (Block.spend b)
  | .scan _ a, n+1 => Block.spend a n
  | _, n+1 => some n

/-- A scan consumes its own breaks. Only a break aimed at an enclosing
scan needs a guard on the continuation of this block. -/
def Block.exits : Block → Bool
  | .step .stop | .step (.countDown _) => true
  | .seq a b | .branch _ a b => a.exits || b.exits
  | .skip | .call _ | .step _ | .scan .. => false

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
  | .call c => .prim (.call rs c)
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
  | .call c => if work then .loan c.bill else .lit 0
  | .step a => .lit (if work then a.cost else a.count)
  | .seq a b => .add (bound work a) (bound work b)
  | .branch g yes no => .add (.lit (if work then g.cost else 0))
      (.worst (bound work yes) (bound work no))
  | .scan s body => .add (.lit (if work then 1 else 0))
      (s.bound (.add (.lit (if work then s.stepCost else 0)) (bound work body)))

/-- Evaluate a pass bound at any set of visit counts. A single proof of
the cost rules handles both concrete reader lengths and a uniform ceiling. -/
def Block.priceAt (work : Bool) (counts : Scan → Nat) : Block → Nat
  | .skip => 0
  | .call c => if work then c.bill.eval (counts (.each c.reader "")) else 0
  | .step a => if work then a.cost else a.count
  | .seq a b => priceAt work counts a + priceAt work counts b
  | .branch g yes no => (if work then g.cost else 0) +
      max (priceAt work counts yes) (priceAt work counts no)
  | .scan s body => (if work then 1 else 0) +
      counts s * ((if work then s.stepCost else 0) + priceAt work counts body)

theorem Block.bound_priceAt (b : Block) (work : Bool) (n : Nat) :
    (b.bound work).eval n = b.priceAt work (Scan.allowance (fun _ => n)) := by
  induction b <;> simp_all [bound, priceAt, Formula.lit, Formula.eval, Scan.bound_eval, Scan.allowance_const]
  cases work <;> simp [Formula.eval, Scan.limit, Scan.factor]

def Frame.start (readers params : List String) (rs : Readers) (args : List Word) : Frame :=
  let sizes := (readers.zip rs).map fun (key,xs) => ("len(" ++ key ++ ")", BitVec.ofNat 32 xs.length)
  { vars := params.zip args ++ sizes }

/-- A uniform step price covers the actual pass from the declared inputs.
Its proof may exploit facts about the initial frame and the visits reached. -/
structure Work (readers params : List String) (body : Block) where
  bill : Loan.Bound
  valid : ∀ rs args n, (∀ xs ∈ rs, xs.length ≤ n) →
    ((body.code rs).run sem (Frame.start readers params rs args) 0).2.Le (.tick (bill.eval n))

def Work.publish {rs ps b} (w : Work rs ps b) (target : Loan.Bound)
    (ok : w.bill.fits target = true) : Work rs ps b :=
  ⟨target, fun inputs args n h =>
    (w.valid inputs args n h).trans (Usage.tick_mono (Loan.Bound.fits_sound ok n))⟩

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
  | onExit
  | counted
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

/-- A width proof protects every intermediate write, including writes
subsequently discarded by a checkpoint. -/
def Block.protects (b : Block) (len : Nat → Nat) (width : Nat) : Prop :=
  ∀ rs, (∀ i, (readAt rs i).length ≤ len i) → ∀ f k,
    ((b.code rs).run sem f k).1.sink.high ≤ f.sink.high + width

/-- Work covers the structural schedule. Width covers the actual peak,
allowing proofs that take control flow into account. Setting every length
to `n` yields the ordinary public ceiling in either case. -/
structure RateQuote (body : Block) (work : Bool) (arity : Nat) (bill : Loan.Bound) where
  rates : Rates
  inRange : Rates.scoped arity rates = true
  same : Rates.uniform rates = bill
  covers : ∀ len, match work with
    | true => body.priceAt true (Scan.allowance len) ≤ Rates.eval len rates
    | false => body.protects len (Rates.eval len rates)

/-- A client can pay a higher price without inspecting how it was
proved. This also covers width certificates obtained by early exit. -/
def RateQuote.weaken {body work arity bill} (q : RateQuote body work arity bill) (p : Rates)
    (scope : Rates.scoped arity p = true) (fits : Rates.fits q.rates p = true) :
    RateQuote body work arity (Rates.uniform p) :=
  ⟨p,scope,rfl,by
    intro len
    have larger := Rates.fits_sound fits len
    have cover := q.covers len
    cases work with
    | true => exact Nat.le_trans cover larger
    | false =>
      intro rs h f k
      exact Nat.le_trans (cover rs h f k) (Nat.add_le_add_left larger _)⟩

theorem longest_le {ns : List Nat} {n : Nat} : ns.foldr max 0 ≤ n ↔ ∀ k ∈ ns, k ≤ n := by
  induction ns with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.forall_mem_cons]

/-- A uniform quote uses the longest reader. A detailed quote can keep
the reader lengths separate. Both refer to the same list of actual sizes. -/
def amount (bill : Loan.Bound) (detail : Option Rates) (ns : List Nat) : Nat :=
  match detail with
  | none => bill.eval (ns.foldr max 0)
  | some rates => Rates.atLengths ns rates

/-- Public field order at the flat word boundary. Inputs are keyed by
reader index so renaming a formal does not change the layout. -/
structure RowLayout where
  inputs : List (Nat × List String) := []
  output : List String := []
  deriving DecidableEq, Repr

structure Func where
  name : String
  target : String
  readers : List String
  params : List String
  returnsWord : Bool
  body : Block
  work : Work readers params body
  output : Width readers params body
  bySteps : Option (RateQuote body true readers.length work.bill) := none
  byWidth : Option (RateQuote body false readers.length output.bill) := none
  rows : RowLayout := {}

def Func.start (f : Func) := Frame.start f.readers f.params

def Func.pass (f : Func) (rs : Readers) (args : List Word) : Frame × Usage :=
  (f.body.code rs).run sem (f.start rs args) 0

def Func.run (f : Func) (rs : Readers) (args : List Word) : List Word × Word :=
  let result := (f.pass rs args).1
  (result.output.reverse, result.env "$result")

def Func.cost (f : Func) (n : Nat) := f.work.bill.eval n

def Func.width (f : Func) (n : Nat) := f.output.bill.eval n

def Func.stepRates (f : Func) : Option Rates := f.bySteps.map RateQuote.rates

def Func.widthRates (f : Func) : Option Rates := f.byWidth.map RateQuote.rates

def Func.costAt (f : Func) (ns : List Nat) := amount f.work.bill f.stepRates ns

def Func.widthAt (f : Func) (ns : List Nat) := amount f.output.bill f.widthRates ns

theorem Func.mono (f : Func) {n m : Nat} (h : n ≤ m) : f.cost n ≤ f.cost m :=
  Loan.Bound.mono _ h

theorem Func.width_mono (f : Func) {n m : Nat} (h : n ≤ m) : f.width n ≤ f.width m :=
  Loan.Bound.mono _ h

end Lorenz.Stream
