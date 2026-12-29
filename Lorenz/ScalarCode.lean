import Lorenz.ScalarLoop

namespace Lorenz.Scalar.WordCode

/-- Pull a postcondition through an edit. Each control signal has its
own continuation. A missing continuation forbids that exit. This keeps
symbolic execution of a repeat faithful to both `break` and `next`. -/
abbrev Exits := Signal → Option (Term String)

def Exits.eval (k : Exits) (f : Frame) := (k f.signal).map (Term.eval f.env)

def Exits.finish (t : Term String) : Exits
  | .normal => some t
  | _ => none

def Exits.more (t done : Term String) : Exits
  | .stop => some done
  | _ => some t

private def Exits.read (k : Exits) (sig : Signal) : Check {t // k sig = some t} :=
  match k sig with
  | some t => pure ⟨t,rfl⟩
  | none => failure

def Transform (p : Edit) : Type :=
  View → (k : Exits) → Check { u : Term String // ∀ (f : Frame) (s : Nat),
    f.signal = .normal → k.eval (p.run sem f s).1 = some (u.eval f.env) }

namespace Transform

def skip : Transform .skip := fun _ k => do
  let ⟨t,eq⟩ ← k.read .normal
  return ⟨t,fun f _ h => by simp [Prog.run,Exits.eval,h,eq]⟩

def mark (signal : Signal) : Transform (.prim (.mark signal)) := fun _ k => do
  let ⟨t,eq⟩ ← k.read signal
  return ⟨t,fun f _ _ => by
    simp only [Prog.run,sem,Exits.eval,eq,Option.map_some]
    rfl⟩

def write (dst : String) (e : Expr) : Transform (.prim (.write dst e)) := fun view k => do
  visit
  let ⟨t,eq⟩ ← k.read .normal
  let ⟨x,hx⟩ ← e.symbol view
  let σ := fun key => if key = dst then x else Term.var key
  (t.subst σ).check view
  return ⟨t.subst σ, by
    intro f s normal
    simp only [Exits.eval,Prog.run,sem,normal,eq,Option.map_some,Option.some.injEq]
    rw [Term.subst_eval]
    apply congrArg (fun env => t.eval env)
    funext key
    change ({f with locals := f.locals.insert dst (e.eval f.env)} : Frame).env key = _
    by_cases same : key = dst
    · simp [σ, same, Frame.env, hx]
    · simp [σ, same, Ne.symm same, Frame.env, Term.eval, Std.HashMap.getElem?_insert]⟩

def seq {p q : Edit} (a : Transform p) (b : Transform q) :
    Transform (.seq p (guarded q)) := fun view k => do
  visit
  let ⟨mid, hq⟩ ← b view k
  let prior : Exits := fun sig => if sig = .normal then some mid else k sig
  let ⟨out, hp⟩ ← a view prior
  return ⟨out, by
    intro f s normal
    rw [← hp f s normal]
    let r := p.run sem f s
    change k.eval ((guarded q).run sem r.1 (r.2.cells.remaining s)).1 = prior.eval r.1
    cases eq : r.1.signal with
    | normal =>
      simp only [guarded,Prog.run,sem,Prog.thenRun,choose,eq,beq_self_eq_true,ite_true,
        Sum.elim_inl,hq _ _ eq]
      simp [Exits.eval,prior,eq]
    | next | stop =>
      simp only [guarded,Prog.run,sem,Prog.thenRun,choose,eq]
      simp [Exits.eval,prior,eq]⟩

def branch (e : Expr) {p q : Edit} (a : Transform p) (b : Transform q) :
    Transform (.seq (.prim (.test e)) (.branch p q)) := fun view k => do
  visit
  let ⟨c,hc⟩ ← e.symbol view
  let ⟨x,hx⟩ ← a view k
  let ⟨y,hy⟩ ← b view k
  (Term.select c x y).check view
  return ⟨.select c x y,by
    intro f s normal
    simp only [Prog.run,sem,Prog.thenRun,choose,Term.eval,← hc,Expr.eval]
    split
    · exact hx f _ normal
    · exact hy f _ normal⟩

private def Iteration (p : Edit) (n : Nat) (t u : Term String) :=
  ∀ (f : Frame) (s : Nat), f.signal = .normal →
    t.eval (Prog.iter ((roundBody p).run sem) n f s).1.env = u.eval f.env

private theorem afterStep {p : Edit} {t u : Term String} {n : Nat}
    (ih : Iteration p n t u) (f : Frame) (s : Nat) :
    let r := sem .step f s
    some (t.eval (Prog.iter ((roundBody p).run sem) n r.1 (r.2.cells.remaining s)).1.env) =
      (Exits.more u t).eval f := by
  cases eq : f.signal with
  | normal =>
    simp [sem,eq,Exits.eval,Exits.more,ih f _ eq]
  | next =>
    simp only [sem,eq,Exits.eval,Exits.more,Option.map_some,Option.some.injEq]
    exact ih {f with signal := .normal} _ rfl
  | stop =>
    have inactive (j : Nat) : (roundBody p).run sem f j = (f,.zero) := by
      simp [roundBody,guarded,Prog.run,sem,Prog.thenRun,choose,eq]
    simp [sem,eq,Exits.eval,Exits.more,Meter.iter_inactive _ f inactive]

private def loop {p : Edit} (a : Transform p) (view : View) (t : Term String) :
    (n : Nat) → Check { u : Term String // Iteration p n t u }
  | 0 => pure ⟨t,fun _ _ _ => rfl⟩
  | n+1 => do
    visit
    let ⟨more,ih⟩ ← loop a view t n
    let ⟨out,ok⟩ ← a view (.more more t)
    return ⟨out,by
      intro f s normal
      apply Option.some.inj
      rw [← ok f (Usage.zero.cells.remaining s) normal]
      simp only [Prog.iter,roundBody,guarded,Prog.run,sem,Prog.thenRun,choose,normal,
        beq_self_eq_true,ite_true,Sum.elim_inl]
      exact afterStep ih _ _⟩

def rep {p : Edit} (n : Nat) (a : Transform p) (eff : Flow p) : Transform (repeatEdit n p eff) :=
  fun view k => do
    let ⟨t,eq⟩ ← k.read .normal
    guard (eff.visits n ≤ 128)
    let ⟨out,ok⟩ ← loop a view t (eff.visits n)
    return ⟨out,by
      intro f s normal
      rw [repeatEdit_eq]
      simp only [Prog.run,sem,Prog.thenRun,Exits.eval,eq,Option.map_some,Option.some.injEq]
      rw [visits_eq p eff]
      exact ok f _ normal⟩

end Transform

inductive Draft where
  | edit (p : Edit) (sym : Transform p) (flow : Flow p)
  | exits (k : Option Answer → Option Answer)

def Draft.finish (d : Draft) (tail : Option Answer) : Option Answer :=
  match d with
  | .edit p sym _ => tail.map fun a =>
    answer a.upper (.seq p (.prim (.suffix a))) (fun view => do
      visit
      let ⟨t, ht⟩ ← a.formula view
      let ⟨out, ok⟩ ← sym view (.finish t)
      return ⟨out, by
        intro f normal
        have pass := ok f 0 normal
        cases eq : (p.run sem f 0).1.signal <;> simp [Exits.eval,Exits.finish,eq] at pass
        exact (ht _ eq).trans pass⟩)
  | .exits k => k tail

def Draft.seq (x y : Draft) : Draft :=
  match x, y with
  | .edit p a u, .edit q b v => .edit (.seq p (guarded q)) (.seq a b) (.seq u v)
  | _, _ => .exits fun tail => x.finish (y.finish tail)

def Draft.branch (e : Expr) (x y : Draft) : Draft :=
  match x, y with
  | .edit p sx a, .edit q sy b =>
    .edit (.seq (.prim (.test e)) (.branch p q)) (.branch e sx sy) (.branch e a b)
  | _, _ => .exits fun tail => do
    let l ← x.finish tail
    let r ← y.finish tail
    return answer (max l.upper r.upper) (.seq (.prim (.test e))
      (.branch (.seq (.prim (.suffix l)) (.prim (.widen (Nat.le_max_left ..))))
               (.seq (.prim (.suffix r)) (.prim (.widen (Nat.le_max_right ..)))))) (fun view => do
      visit
      let ⟨c,hc⟩ ← e.symbol view
      let ⟨a, ha⟩ ← l.formula view
      let ⟨b, hb⟩ ← r.formula view
      (Term.select c a b).check view
      return ⟨.select c a b, by
        intro f normal
        simp only [Prog.run, sem, Prog.thenRun, choose, Term.eval, ← hc, Expr.eval]
        split
        · exact ha f normal
        · exact hb f normal⟩)

/-- The parser keeps the payload small and independent of the types in `Prog`. -/
inductive Stmt where
  | skip
  | write (dst : String) (e : Expr)
  | mark (flag : Signal)
  | seq (x y : Stmt)
  | branch (e : Expr) (x y : Stmt)
  | rep (n : Nat) (body : Stmt)
  | ret (e : Expr)

def lower : Stmt → Option Draft
  | .skip => some (.edit .skip .skip (.normal (fun _ _ h => h)))
  | .write dst e => some (.edit (.prim (.write dst e)) (.write dst e) (.normal (fun _ _ h => h)))
  | .mark flag => some (.edit (.prim (.mark flag)) (.mark flag) (.mark flag))
  | .seq x y => return Draft.seq (← lower x) (← lower y)
  | .branch e x y => return Draft.branch e (← lower x) (← lower y)
  | .rep n body => do
    let .edit p sym flow ← lower body | none
    return .edit (repeatEdit n p flow) (.rep n sym flow) (.normal fun _ _ _ => rfl)
  | .ret e => some (.exits fun _ => some (answer e.upper (.prim (.ret e)) (fun view => do
    visit
    let ⟨t,h⟩ ← e.symbol view
    t.check view
    return ⟨t, fun f _ => h f.env⟩)))

end Lorenz.Scalar.WordCode
