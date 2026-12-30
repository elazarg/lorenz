import Lorenz.Loan.Pass
import Lorenz.Loan.Start

/-!
# Exact work and writeback for forward loans

The prelude and each visit may branch on register values. Measure the
selected path, including the price of the test. The loan machine charges
the expression's quoted cost for each assignment and word test. The
setup tick is independent of the input length, even on an empty buffer.
-/
namespace Lorenz.Loan
open Scalar

namespace Edit

def costAt (e : Edit) (v : Env) : Nat :=
  match e with
  | .skip => 0
  | .assign _ a => a.cost + 1
  | .seq a b => a.costAt v + b.costAt (a.apply v)
  | .branch t a b =>
    WordCode.guardCost t t.cost + (if t.eval v != 0 then a.costAt v else b.costAt v)

/-- A visit includes one tick for the cursor. The final binding is the
word written back to the visited position. -/
def stepAt (e : Edit) (key : String) (v : Env) (x : Word) : Env × Nat :=
  let w := put v key x
  (e.apply w, 1 + e.costAt w)

def accumulate (e : Edit) (key : String) (s : Env × Nat) (x : Word) : Env × Nat :=
  let t := e.stepAt key s.1 x
  (t.1, s.2 + t.2)

end Edit

/-- A right-associated chain of scalar edits ending in a single forward
scan. The end of the chain contributes no additional prelude charge. -/
inductive Measured.Shape (key : String) (edit : Edit) : Edit → Block → Prop where
  | loop : Shape key edit .skip (.loop (Each.loop key) edit.loan)
  | seq (a : Edit) {pre b} (rest : Shape key edit pre b) :
    Shape key edit (.seq a pre) (.seq a.loan b)

structure Measured (f : Func) where
  key : String
  pre : Edit
  edit : Edit
  shape : Measured.Shape key edit pre f.body
  distinct : (("len(" ++ f.target ++ ")") :: f.params).Nodup
  arity : f.readers = []
  single : f.returnsWord = false
  mutable : f.readOnly = false

namespace Measured

private def recognize : (b : Block) →
    Option {p : String × Edit × Edit // Shape p.1 p.2.2 p.2.1 b}
  | .loop ⟨.target, .each key false none⟩ body => do
    let ⟨e,h⟩ ← Edit.read? body
    return ⟨(key,.skip,e), by rw [← h]; exact .loop⟩
  | .seq a b => do
    let ⟨x,h⟩ ← Edit.read? a
    let ⟨p,k⟩ ← recognize b
    return ⟨(p.1,.seq x p.2.1,p.2.2), by rw [← h]; exact .seq x k⟩
  | _ => none

def check (f : Func) : Option (Measured f) := do
  if a : f.readers = [] then
    if r : f.returnsWord = false then
      if m : f.readOnly = false then
        if d : (("len(" ++ f.target ++ ")") :: f.params).Nodup then
          let ⟨p,h⟩ ← recognize f.body
          return ⟨p.1,p.2.1,p.2.2,h,d,a,r,m⟩
  none

variable {f : Func} (p : Measured f)

def start (xs args : List Word) : Env × Nat :=
  let v := (f.initial xs [] args).env
  (p.pre.apply v, p.pre.costAt v + 1)

def summary (xs args : List Word) : Env × Nat :=
  xs.foldl (p.edit.accumulate p.key) (p.start xs args)

def output (xs args : List Word) : List Word :=
  Each.scan (p.edit.step p.key) (p.start xs args).1 xs

variable {len : Nat}

private theorem uniform (e : Edit) (sizes : Input → Nat) :
    e.loan.compileFor len sizes = e.loan.compile len len := by
  unfold Block.compile
  induction e <;> simp_all [Edit.loan, Block.compileFor]

private theorem after_edit (e : Edit) (b : Block) (s : State len) (live : s.flow = .active)
    (paid : ((e.loan.compile len len).run sem s 0).2 = Usage.tick (e.costAt s.env)) :
    let t := (e.loan.compile len len).run sem s 0
    let u := (b.compile len len).run sem t.1 0
    ((e.loan.seq b).compile len len).run sem s 0 = (u.1,(Usage.tick (e.costAt s.env)).seq u.2) := by
  have active := (e.loan_apply s 0 live).1
  unfold Block.compile at paid
  simp only [Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem,
    show (((e.loan.compileFor len (fun _ => len)).run sem s 0).1.flow) = .active from active,
    BEq.rfl, ite_true, Sum.elim_inl, Usage.zero_seq, paid]
  rfl

private theorem charged (e : Edit) (s : State len) (live : s.flow = .active) :
    ((e.loan.compile len len).run sem s 0).2 = Usage.tick (e.costAt s.env) := by
  induction e generalizing s with
  | skip | assign => rfl
  | seq a b ha hb =>
    obtain ⟨active,_,_,_,env⟩ := a.loan_apply s 0 live
    rw [Edit.loan, after_edit a _ s live (ha _ live)]
    dsimp only
    rw [hb _ active, env, Usage.tick_seq, Edit.costAt]
  | branch t a b ha hb =>
    simp only [Edit.loan, Block.compile, Block.compileFor, Prog.run, Prog.thenRun, sem,
      State.test, Edit.costAt]
    split
    · exact (congrArg ((Usage.tick (Test.word t).cost).seq) (ha s live)).trans (Usage.tick_seq ..)
    · exact (congrArg ((Usage.tick (Test.word t).cost).seq) (hb s live)).trans (Usage.tick_seq ..)

private def visit (e : Edit) (key : String) (n : Nat) : Block.Program n :=
  .seq (.prim (.visit (Each.loop key)))
    (.branch (.seq (e.loan.compile n n) (.prim (.advance (Each.loop key)))) .skip)

/-- The consumed prefix has already been overwritten. The rest still
agrees with the input of the functional fold. -/
private theorem iterate (e : Edit) (key : String) (xs pre : List Word) (s : State len)
    (q : Nat) (data : s.data.toList = pre ++ xs) (span : s.span = len)
    (live : s.flow = .active) (pos : s.cursor = ⟨pre.length,xs.length⟩) :
    let t := Prog.iter ((visit e key len).run sem) xs.length s 0
    let summary := xs.foldl (e.accumulate key) (s.env,q)
    t.1.flow = .active ∧ t.1.env = summary.1 ∧
    t.1.data.toList = pre ++ Each.scan (e.step key) s.env xs ∧
    (Usage.tick q).seq t.2 = Usage.tick summary.2 := by
  induction xs generalizing pre s q with
  | nil => exact ⟨live,rfl,data,Usage.seq_zero (Usage.valid_tick _)⟩
  | cons x xs ih =>
    have lt : pre.length < len := by
      have h := s.data.length_toList
      rw [data,List.length_append,List.length_cons] at h
      omega
    have head : s.read .target pre.length = x := by
      have h : s.data.toList[pre.length]? = some x := by simp [data]
      rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem lt] at h
      simp only [State.read,span,lt,ite_true,Vector.getD,Array.getD]
      rw [dite_eq_left (by simpa using lt : pre.length < s.data.toArray.size)]
      exact Option.some.inj h
    have enter : s.visit (Each.loop key) = .inl (s.put key x) := by
      simp [State.visit, pos, live, Each.loop, State.size, span, lt, head]
    let t := ((e.loan.compile len len).run sem (s.put key x) 0).1
    obtain ⟨a,w,c,d,v⟩ := e.loan_apply (s.put key x) 0 live
    change t.flow = _ at a
    change t.span = _ at w
    change t.cursor = _ at c
    change t.data = _ at d
    change t.env = _ at v
    rw [Edit.loan_put] at v
    have update : t.advance (Each.loop key) =
        {t with data := s.data.setIfInBounds pre.length (t.env key),
                cursor := ⟨pre.length+1, xs.length⟩, flow := .active} := by
      simp [State.advance, Each.loop, State.write, c, pos, w, span, lt, a, d, State.put]
    have one : (visit e key len).run sem s 0 =
        (t.advance (Each.loop key), Usage.tick (e.stepAt key s.env x).2) := by
      have paid := charged e (s.put key x) live
      rw [Edit.loan_put] at paid
      simp only [visit, Prog.run, Prog.thenRun, sem, enter, Sum.elim_inl]
      change (_, (Usage.tick 1).seq
        (((e.loan.compile len len).run sem (s.put key x) 0).2.seq .zero)) = _
      rw [paid, Usage.seq_zero (Usage.valid_tick _), Usage.tick_seq]
      rfl
    simp only [List.length_cons, Prog.iter, Prog.thenRun, one, update, List.foldl_cons,
      ← Usage.seq_assoc, Usage.tick_seq, Each.scan, Edit.step, Edit.stepBy, Expr.eval,
      Expr.run, Edit.accumulate, Edit.stepAt]
    rw [← v, List.append_cons]
    apply ih
    · simp [Vector.toList_setIfInBounds,data,List.set_append_right]
    · exact w.trans span
    · rfl
    · simp

private theorem Shape.schedule {key e pre b} (shape : Shape key e pre b)
    (sizes : Input → Nat) (target : sizes .target = len) :
    b.compileFor len sizes = b.compile len len := by
  induction shape with
  | loop =>
    unfold Block.compile
    simp only [Block.compileFor, Each.loop, target, uniform e sizes]
    rfl
  | seq x _ ih =>
    unfold Block.compile at *
    simp only [Block.compileFor, uniform x sizes, ih]
    rfl

private theorem Shape.correct {key e pre b} (shape : Shape key e pre b)
    (s : State len) (q : Nat) (live : s.flow = .active) (span : s.span = len) :
    let t := (b.compile len len).run sem s 0
    let v := pre.apply s.env
    let summary := s.data.toList.foldl (e.accumulate key) (v,q + pre.costAt s.env + 1)
    t.1.flow = .active ∧ t.1.env = summary.1 ∧
    t.1.data.toList = Each.scan (e.step key) v s.data.toList ∧
    (Usage.tick q).seq t.2 = Usage.tick summary.2 := by
  induction shape generalizing s q with
  | loop =>
    let u := (s.startLoop (Each.loop key)).1
    have pos : u.cursor = ⟨0,s.data.toList.length⟩ := by
      simp [u, State.startLoop, Each.loop, State.size, span]
    have h := iterate e key s.data.toList [] u (q+1) rfl span live pos
    rw [Vector.length_toList, List.nil_append] at h
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    let t := Prog.iter ((visit e key len).run sem) len u 0
    change (Usage.tick q).seq ((Usage.tick 1).seq (t.2.seq .zero)) = _
    rw [← Usage.seq_assoc, Usage.tick_seq, ← Usage.seq_assoc]
    have work := h.2.2.2
    rw [Usage.seq_zero (by rw [work]; exact Usage.valid_tick _)]
    exact work
  | seq a rest ih =>
    have paid := charged a s live
    obtain ⟨active,width,_,data,env⟩ := a.loan_apply s 0 live
    have h := ih _ (q + a.costAt s.env) active (width.trans span)
    dsimp only at h ⊢
    rw [after_edit a _ s live paid]
    dsimp only
    rw [data,env] at h
    rw [← Usage.seq_assoc, Usage.tick_seq, Edit.costAt, ← Nat.add_assoc]
    exact h

/-- Full execution agrees with one left-to-right fold and a scan of the
updated binders. The equality includes the complete resource receipt. -/
theorem execute (xs args : List Word) :
    let t := f.execute xs [] args
    t.1.flow = .active ∧ t.1.env = (p.summary xs args).1 ∧
    t.1.data.toList = p.output xs args ∧ t.2 = Usage.tick (p.summary xs args).2 := by
  let s := f.initial xs [] args
  have data : s.data.toList = xs := by simp [s, Func.initial]
  have h := p.shape.correct s 0 rfl rfl
  dsimp only at h ⊢
  rw [data, Nat.zero_add, Usage.tick_zero, Usage.zero_seq] at h
  rw [← p.shape.schedule s.size (len := xs.length) rfl] at h
  exact h

theorem steps (xs args : List Word) :
    (f.execute xs [] args).2.steps.peak = (p.summary xs args).2 := by
  rw [(p.execute xs args).2.2.2]
  rfl

theorem run (xs args : List Word) :
    (f.run xs [] args).1 = p.output xs args :=
  (p.execute xs args).2.2.1

theorem summary_le (xs args : List Word) :
    (p.summary xs args).2 ≤ f.cost xs.length := by
  rw [← p.steps]
  exact (f.sound xs [] args).1.1

theorem output_length (xs args : List Word) :
    (p.output xs args).length = xs.length := by
  rw [← p.run, Func.length]

include p in
theorem result (xs args : List Word) : (f.run xs [] args).2 = 0 := by
  change (f.execute xs [] args).1.result = 0
  rw [State.result,(p.execute xs args).1]

/- The fold specifies each register as a function of its predecessors.
Repeatedly looking up an unchanged register can reevaluate earlier tests.
For executable reference checks, use the proved equivalent machine with
a materialized register map. -/
private def measure (_ : Measured f) (xs args : List Word) : Env × Nat :=
  let t := f.execute xs [] args
  (t.1.env,t.2.steps.peak)

private def writeback (_ : Measured f) (xs args : List Word) : List Word :=
  (f.run xs [] args).1

@[csimp] private theorem summary_eq : @summary = @measure := by
  funext f p xs args
  exact Prod.ext (p.execute xs args).2.1.symm (p.steps xs args).symm

@[csimp] private theorem output_eq : @output = @writeback := by
  funext f p xs args
  exact (p.run xs args).symm

end Measured
end Lorenz.Loan
