import Lorenz.Stream.Fast

/-!
# Client acceptance of a stream result

Append one assignment to the provider, after all its scans. The provider's
published work pays for the original pass. The client pays for one scalar
expression and one write, even when the provider has a looser public tariff.
The new assignment cannot touch the output or its scratch high-water mark.
-/
namespace Lorenz.Stream
open Scalar

namespace Acceptance

private def appendTest (body : Block) (e : Expr) : Block :=
  .seq body (.step (.assign "$result" e))

private theorem sink (body : Block) (e : Expr) (rs : Readers) (f : Frame) (k : Nat) :
    (((appendTest body e).code rs).run sem f k).1.sink = ((body.code rs).run sem f k).1.sink := by
  simp only [appendTest, Block.code, Prog.run, Prog.thenRun, guardRunning_run]
  split <;> rfl

private theorem take_scope {arity : Nat} (key : List Factor) (p : Rates)
    (ok : Rates.scoped arity p = true) :
    Rates.scoped arity (Polynomial.take key p).2 = true := by
  induction p with
  | nil => rfl
  | cons row p ih =>
    obtain ⟨is,c⟩ := row
    simp only [Rates.scoped, List.all_cons, Bool.and_eq_true] at ok
    rw [Polynomial.take]
    split
    · exact ok.2
    · exact Bool.and_eq_true_iff.mpr ⟨ok.1,ih ok.2⟩

private theorem plus_scope {arity : Nat} (p q : Rates)
    (x : Rates.scoped arity p = true) (y : Rates.scoped arity q = true) :
    Rates.scoped arity (Rates.plus p q) = true := by
  unfold Rates.plus
  induction p generalizing q with
  | nil => exact y
  | cons row p ih =>
    obtain ⟨is,c⟩ := row
    simp only [Rates.scoped, List.all_cons, Bool.and_eq_true] at x
    rw [Polynomial.merge]
    exact Bool.and_eq_true_iff.mpr ⟨x.1, ih _ x.2 (take_scope is q y)⟩

private def bill (f : Func) (e : Expr) : Loan.Bound :=
  match f.bySteps with
  | none => f.work.bill.plus (.lit (e.cost + 1))
  | some q => Rates.uniform (Rates.plus q.rates (Rates.lit (e.cost + 1)))

private theorem bill_eval (f : Func) (e : Expr) (n : Nat) :
    (bill f e).eval n = f.cost n + (e.cost + 1) := by
  unfold bill Func.cost
  cases f.bySteps with
  | none => simp [Loan.Bound.eval]
  | some q =>
    simp only [Rates.uniform_eval, Rates.eval_plus, Rates.eval_lit]
    rw [← Rates.uniform_eval, q.same]

private def work (f : Func) (e : Expr) : Loan.Quote ((appendTest f.body e).bound true).bound where
  bill := bill f e
  valid n := by
    have h := f.work.valid n
    rw [Formula.bound_eval] at h
    rw [bill_eval, Formula.bound_eval]
    simpa [appendTest, Block.bound, Formula.eval, Formula.lit, Act.cost, Func.cost] using
      Nat.add_le_add_right h (e.cost + 1)

private def steps (f : Func) (e : Expr) :
    Option (RateQuote (appendTest f.body e) true f.readers.length (work f e).bill) :=
  match h : f.bySteps with
  | none => none
  | some q =>
    some {
      rates := Rates.plus q.rates (Rates.lit (e.cost + 1))
      inRange := plus_scope _ _ q.inRange (by simp [Rates.lit, Rates.scoped])
      same := by simp [work, bill, h]
      covers := fun len => by
        simp only [Rates.eval_plus, Rates.eval_lit]
        exact Nat.add_le_add_right (q.covers len) _
    }

private def width (f : Func) (e : Expr) : Width f.readers f.params (appendTest f.body e) :=
  { f.output with
    valid := fun rs args n h => by
      rw [sink]
      exact f.output.valid rs args n h }

private def widthBy {body arity bill} (e : Expr) (q : RateQuote body false arity bill) :
    RateQuote (appendTest body e) false arity bill :=
  { q with
    covers := fun len rs h f k => by
      rw [sink]
      exact q.covers len rs h f k }

end Acceptance

/-- A client predicate replaces the return word. Source clients may name
only the original result. A constant predicate also works on a wordless pass. -/
def Func.accept (f : Func) (e : Expr) : Func :=
  { f with
    returnsWord := true
    body := Acceptance.appendTest f.body e
    work := Acceptance.work f e
    output := Acceptance.width f e
    bySteps := Acceptance.steps f e
    byWidth := f.byWidth.map (Acceptance.widthBy e) }

namespace Func
variable (f : Func) (e : Expr)

@[simp] theorem returnsWord_accept : (f.accept e).returnsWord = true := rfl

theorem body_accept : (f.accept e).body = .seq f.body (.step (.assign "$result" e)) := rfl

@[simp] theorem exits_accept : (f.accept e).body.exits = f.body.exits := by
  simp [body_accept, Block.exits]

@[simp] theorem stepRates_accept :
    (f.accept e).stepRates = f.stepRates.map fun p => Rates.plus p (Rates.lit (e.cost + 1)) := by
  simp only [stepRates, accept, Acceptance.steps]
  split <;> simp_all

@[simp] theorem widthRates_accept : (f.accept e).widthRates = f.widthRates := by
  simp only [widthRates, accept]
  cases f.byWidth <;> rfl

@[simp] theorem cost_accept (n : Nat) : (f.accept e).cost n = f.cost n + (e.cost + 1) :=
  Acceptance.bill_eval f e n

@[simp] theorem width_accept (n : Nat) : (f.accept e).width n = f.width n := rfl

theorem inferred_accept : (f.accept e).output.inferred = f.output.inferred := rfl

theorem witness_accept : (f.accept e).output.witness = f.output.witness := rfl

@[simp] theorem costAt_accept (ns : List Nat) :
    (f.accept e).costAt ns = f.costAt ns + (e.cost + 1) := by
  unfold costAt
  rw [stepRates_accept]
  cases f.stepRates with
  | none => exact cost_accept f e _
  | some p => simp [amount, Rates.atLengths, Rates.eval_plus, Rates.eval_lit]

@[simp] theorem widthAt_accept (ns : List Nat) :
    (f.accept e).widthAt ns = f.widthAt ns := by
  unfold widthAt
  rw [widthRates_accept]
  rfl

/-- The same client test preserves every pointwise comparison between
two providers' published prices, including reader-specific prices. -/
theorem accept_prices_iff (g : Func) (ns : List Nat) :
    ((f.accept e).costAt ns ≤ (g.accept e).costAt ns ∧
      (f.accept e).widthAt ns ≤ (g.accept e).widthAt ns) ↔
    (f.costAt ns ≤ g.costAt ns ∧ f.widthAt ns ≤ g.widthAt ns) := by
  simp

theorem sink_accept (rs : Readers) (args : List Word) :
    ((f.accept e).pass rs args).1.sink = (f.pass rs args).1.sink :=
  Acceptance.sink f.body e rs (f.start rs args) 0

theorem peak_accept (rs : Readers) (args : List Word) :
    ((f.accept e).pass rs args).1.sink.high = (f.pass rs args).1.sink.high :=
  congrArg Sink.high (f.sink_accept e rs args)

theorem output_accept (rs : Readers) (args : List Word) :
    ((f.accept e).run rs args).1 = (f.run rs args).1 :=
  congrArg (fun s => s.data.reverse) (f.sink_accept e rs args)

/-- A well-scoped stream cannot break past the end of the provider.
Breaks inside scans are consumed by the scans themselves. -/
theorem pass_accept (rs : Readers) (args : List Word) (closed : f.body.exits = false) :
    (f.accept e).pass rs args =
      let r := f.pass rs args
      (r.1.write "$result" (e.eval r.1.env), r.2.seq (.tick (e.cost + 1))) := by
  unfold pass
  rw [body_accept, Block.code, closed]
  rfl

/-- Only the step meter changes. The additional amount is independent
of the provider's data and of the value of the test. -/
theorem usage_accept (rs : Readers) (args : List Word) (closed : f.body.exits = false) :
    ((f.accept e).pass rs args).2 =
      .tick ((f.pass rs args).2.steps.peak + (e.cost + 1)) := by
  rw [pass_accept f e rs args closed, Fast.pass_eq]
  exact Usage.tick_seq _ _

theorem run_accept (rs : Readers) (args : List Word) (closed : f.body.exits = false) :
    (f.accept e).run rs args = ((f.run rs args).1, e.eval (f.pass rs args).1.env) := by
  simp only [run, pass_accept f e rs args closed, Frame.env_write, ite_true]
  rfl

end Func

end Lorenz.Stream
