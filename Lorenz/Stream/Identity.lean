import Lorenz.BitTest
import Lorenz.Stream.LocalScan
import Lorenz.Stream.Polarity
import Lorenz.Stream.RangeChecks

/-!
# Reusing a stage up to slot renaming

Try one slot relation for the whole frame, then a private scope for each
visit. A resolved query gets a fresh private scope. The check compares its linked definition
and actual arguments. Execution costs are allowed to differ.
-/
namespace Lorenz.Stream.Identity
open Scalar Loan.Alpha

private def atom {α : Type} [DecidableEq α] (x y : α) : Check (PLift (x = y)) :=
  if h : x = y then return ⟨h⟩ else failure

-- The preflight bounds the plain syntax. Charge the relation searches and
-- linked formulas to the same budget used for nested read-only queries.
mutual
private def expr (ns : Names) : (a b : Expr) →
    Check (PLift (∀ l r, Matches ns l r → a.eval l = b.eval r))
  | .lit x, .lit y => do
    let ⟨h⟩ ← atom x y
    return ⟨fun _ _ _ => h⟩
  | .var x, .var y => do
    let ⟨k⟩ ← lookup x y ns
    return ⟨fun _ _ h => h _ _ k⟩
  | .unary u x, .unary v y => do
    let ⟨op⟩ ← atom u v
    let ⟨t⟩ ← expr ns x y
    return ⟨by subst v; exact fun _ _ h => congrArg u.eval (t _ _ h)⟩
  | .bin u x s, .bin v y t => do
    let ⟨op⟩ ← atom u v
    let ⟨left⟩ ← expr ns x y
    let ⟨right⟩ ← expr ns s t
    return ⟨by
      subst v
      intro l r h
      change u.eval (x.eval l) (s.eval l) = _
      rw [left l r h,right l r h]
      rfl⟩
  | .select i x s, .select j y t => do
    let ⟨test⟩ ← expr ns i j
    let ⟨left⟩ ← expr ns x y
    let ⟨right⟩ ← expr ns s t
    return ⟨by
      intro l r h
      change (if i.eval l != 0 then x.eval l else s.eval l) = _
      rw [test l r h,left l r h,right l r h]
      rfl⟩
  | .call f xs, .call g ys => do
    let ⟨x,hx⟩ ← f.formula .linked
    x.check .linked
    let ⟨y,hy⟩ ← g.formula .linked
    y.check .linked
    let ⟨same⟩ ← atom x y
    let ⟨args⟩ ← arguments ns xs ys
    return ⟨by
      intro l r h
      change (f.run (xs.run l).1).1 = (g.run (ys.run r).1).1
      rw [hx,hy,same,args l r h]⟩
  | _, _ => failure

private def arguments (ns : Names) : (a b : Args) →
    Check (PLift (∀ l r, Matches ns l r → (a.run l).1 = (b.run r).1))
  | .nil, .nil => return ⟨fun _ _ _ => rfl⟩
  | .cons x xs, .cons y ys => do
    let ⟨head⟩ ← expr ns x y
    let ⟨tail⟩ ← arguments ns xs ys
    return ⟨by
      intro l r h
      change x.eval l :: (xs.run l).1 = _
      rw [head l r h,tail l r h]
      rfl⟩
  | _, _ => failure
end

private structure Walk (ns : Names) (a b : Scan) : Prop where
  inputs : ∀ rs, a.inputs rs = b.inputs rs
  visits : ∀ rs, a.visits rs = b.visits rs
  advance : ∀ f g, Related ns f g → Related ns (a.advance f) (b.advance g)

private def scan (ns : Names) : (a b : Scan) → Check (PLift (Walk ns a b))
  | .each i x, .each j y => do
    let ⟨r⟩ ← atom i j
    let ⟨k⟩ ← lookup x y ns
    return ⟨by
      subst j
      refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
      intro f g h
      cases c : f.cursors with
      | nil => simpa [Scan.advance,← h.cursors,c] using h
      | cons pair rest =>
        simp [Scan.advance,← h.cursors,c]
        exact (h.move _).write k rfl⟩
  | .times n, .times m => do
    let ⟨eq⟩ ← atom n m
    return ⟨by
      subst n
      refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
      intro f g h
      cases c : f.cursors <;> simpa [Scan.advance,← h.cursors,c] using h⟩
  | .rows i d, .rows j e => do
    let ⟨reader⟩ ← atom i j
    let ⟨stride⟩ ← atom d e
    return ⟨by
      subst j e
      exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ h => by simpa using h⟩⟩
  | .zip i j x y, .zip k l a b => do
    let ⟨left⟩ ← atom i k
    let ⟨right⟩ ← atom j l
    let ⟨u⟩ ← lookup x a ns
    let ⟨v⟩ ← lookup y b ns
    return ⟨by
      subst k l
      refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
      intro f g h
      cases c : f.cursors with
      | nil => simpa [Scan.advance,← h.cursors,c] using h
      | cons pair rest =>
        simp [Scan.advance,← h.cursors,c]
        exact ((h.move _).write u rfl).write v rfl⟩
  | .merge i j x y p s, .merge k l a b q t => do
    let ⟨left⟩ ← atom i k
    let ⟨right⟩ ← atom j l
    let ⟨u⟩ ← lookup x a ns
    let ⟨v⟩ ← lookup y b ns
    let ⟨item⟩ ← lookup s t ns
    let ⟨prefer⟩ ← expr ns p q
    return ⟨by
      subst k l
      refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
      intro f g h
      cases c : f.cursors with
      | nil => simpa [Scan.advance,← h.cursors,c] using h
      | cons pair rest =>
        have heads := (h.write u (rfl : pair.1.head?.getD 0#32 = _)).write v
          (rfl : pair.2.head?.getD 0#32 = _)
        simp [Scan.advance,← h.cursors,c,prefer _ _ heads.env]
        split <;> exact (h.move _).write item rfl⟩
  | _, _ => failure

private theorem setSink {ns : Names} {f g : Frame} (h : Related ns f g) {s t : Sink} (eq : s = t) :
    Related ns {f with sink := s} {g with sink := t} :=
  ⟨h.env,eq,h.cursors,h.stopped⟩

private theorem leave {ns : Names} {f g : Frame} (h : Related ns f g) :
    Related ns (Act.leave.apply f) (Act.leave.apply g) :=
  ⟨h.env,h.sink,congrArg List.tail h.cursors,rfl⟩

private def action (ns : Names) : (a b : Act) → Check (PLift
    ((Block.step a).exits = (Block.step b).exits ∧
      ∀ f g, Related ns f g → Related ns (a.apply f) (b.apply g)))
  | .assign x a, .assign y b => do
    let ⟨k⟩ ← lookup x y ns
    let ⟨e⟩ ← expr ns a b
    return ⟨rfl,fun _ _ h => h.write k (e _ _ h.env)⟩
  | .emit a, .emit b => do
    let ⟨e⟩ ← expr ns a b
    return ⟨rfl,fun _ _ h => setSink h (by rw [h.sink,e _ _ h.env])⟩
  | .finish a, .finish b => do
    let ⟨e⟩ ← expr ns a b
    return ⟨rfl,fun _ _ h => setSink h (by rw [h.sink,e _ _ h.env])⟩
  | .countDown x, .countDown y => do
    let ⟨k⟩ ← lookup x y ns
    return ⟨rfl,by
      intro f g h
      rw [Act.apply,Act.apply,h.env _ _ k]
      split
      · exact ⟨h.env,h.sink,h.cursors,rfl⟩
      · exact h.write k rfl⟩
  | .update i x a p, .update j y b q => do
    let ⟨old⟩ ← lookup x y ns
    let ⟨hit⟩ ← lookup p q ns
    let ⟨index⟩ ← expr ns i j
    let ⟨value⟩ ← expr ns a b
    return ⟨rfl,by
      intro f g h
      simp only [Act.apply,index _ _ h.env,h.sink]
      split
      · exact h.write hit rfl
      · rename_i w _
        have prev := h.write old (rfl : w = _)
        exact (setSink prev (by rw [value _ _ prev.env])).write hit rfl⟩
  | .advance a, .advance b => do
    let ⟨walk⟩ ← scan ns a b
    return ⟨rfl,walk.advance⟩
  | .leave, .leave => return ⟨rfl,fun _ _ h => leave h⟩
  | .stop, .stop => return ⟨rfl,fun _ _ h => ⟨h.env,h.sink,h.cursors,rfl⟩⟩
  | _, _ => failure

private def Choice (ns : Names) : Sum Frame Frame → Sum Frame Frame → Prop
  | .inl f, .inl g | .inr f, .inr g => Related ns f g
  | _, _ => False

private theorem flag_test (p : Bool) : (flag p != 0) = p := by
  cases p <;> decide

private def maskEq (x : Expr) (k : Word) : Expr :=
  let keep := Expr.bin .eq x (.lit k)
  match x with
  | .bin .band _ (.lit m) | .bin .band (.lit m) _ =>
    if m = k ∧ BitTest.single m then x else keep
  | _ => keep

private theorem maskEq_ok (x : Expr) (k : Word) (env : Env) :
    (x.eval env == k) = ((maskEq x k).eval env != 0) := by
  unfold maskEq
  dsimp only
  split
  · split
    · rename_i y m h
      change (y.eval env &&& m == k) = (y.eval env &&& m != 0)
      rw [← h.1,BitTest.set_eq _ h.2]
    · apply Eq.symm; apply flag_test
  · split
    · rename_i m y _ h
      change (m &&& y.eval env == k) = (m &&& y.eval env != 0)
      rw [← h.1,BitVec.and_comm,BitTest.set_eq _ h.2]
    · apply Eq.symm; apply flag_test
  · apply Eq.symm; apply flag_test

private def orientMask : Expr → Expr
  | .bin .band (.lit m) x => .bin .band x (.lit m)
  | e => e

private theorem orientMask_ok (e : Expr) (env : Env) :
    (orientMask e).eval env = e.eval env := by
  unfold orientMask
  split
  · apply BitVec.and_comm
  · rfl

/-- A branch observes only zero versus nonzero. Preserve exact words in
indices, emissions, assignments and returns. -/
private def condition (e : Expr) : Expr :=
  orientMask <| match e with
  | .bin .eq x (.lit k) | .bin .eq (.lit k) x => maskEq x k
  | .bin .ne x (.lit 0) | .bin .ne (.lit 0) x => x
  | x => x

private theorem condition_ok (e : Expr) (env : Env) :
    (e.eval env != 0) = ((condition e).eval env != 0) := by
  unfold condition
  rw [orientMask_ok]
  split
  · rw [← maskEq_ok]; apply flag_test
  · rw [← maskEq_ok,Bool.beq_comm]; apply flag_test
  · apply flag_test
  · rename_i x _
    change (flag (0 != x.eval env) != 0) = (x.eval env != 0)
    rw [flag_test,bne_comm]
  · rfl

private def predicate (ns : Names) (a b : Expr) : Check (PLift (∀ l r, Matches ns l r →
    (a.eval l != 0) = (b.eval r != 0))) :=
  (do let ⟨e⟩ ← expr ns a b
      return ⟨fun l r h => congrArg (· != 0) (e l r h)⟩) <|> RangeChecks.compare ns a b

/-- A condition can be compared even when the underlying words differ. -/
def sameCondition (ns : Names) (a b : Expr) : Check (PLift
    (∀ l r, Matches ns l r → (a.eval l != 0) = (b.eval r != 0))) := do
  let ⟨e⟩ ← predicate ns (condition a) (condition b)
  return ⟨by
    intro l r h
    rw [condition_ok a,condition_ok b,e _ _ h]⟩

private def test (ns : Names) : (a b : Test) → Check (PLift
    (∀ rs f g, Related ns f g → Choice ns (a.choose rs f) (b.choose rs g)))
  | .cond a, .cond b => do
    let ⟨e⟩ ← sameCondition ns a b
    return ⟨by
      intro rs f g h
      rw [Test.choose,Test.choose,e _ _ h.env]
      split <;> exact h⟩
  | .probe i a x, .probe j b y => do
    let ⟨reader⟩ ← atom i j
    let ⟨k⟩ ← lookup x y ns
    let ⟨e⟩ ← expr ns a b
    return ⟨by
      intro rs f g h
      rw [Test.choose,Test.choose,reader,e _ _ h.env]
      split
      · exact h.write k rfl
      · exact h⟩
  | .running, .running => return ⟨by
      intro rs f g h
      rw [Test.choose,Test.choose,h.stopped]
      split <;> exact h⟩
  | _, _ => failure

private def Same (ns : Names) (p q : Prog Op Frame Frame) : Prop :=
  ∀ f g k j, Related ns f g → Related ns (p.run sem f k).1 (q.run sem g j).1

variable {ns : Names} {p q x y : Prog Op Frame Frame}

private theorem Same.seq (h : Same ns p q) (g : Same ns x y) :
    Same ns (.seq p x) (.seq q y) := by
  intro f t k j prev
  simp only [Prog.run,Prog.thenRun]
  exact g _ _ _ _ (h f t k j prev)

private theorem Same.guard (h : Same ns p q) (flag : Bool) :
    Same ns (guardRunning flag p) (guardRunning flag q) := by
  intro f g k j prev
  rw [guardRunning_run,guardRunning_run,prev.stopped]
  split
  · exact prev
  · exact h _ _ _ _ prev

private theorem Same.loop (h : Same ns p q) (n : Nat) :
    Same ns (.loop n p) (.loop n q) := by
  induction n with
  | zero => exact fun _ _ _ _ prev => prev
  | succ n ih => exact h.seq ih

private theorem branch {a b : Test} (rs : Readers)
    (pick : ∀ f g, Related ns f g → Choice ns (a.choose rs f) (b.choose rs g))
    (l : Same ns p q) (r : Same ns x y) :
    Same ns (.seq (.prim (.test rs a)) (.branch p x))
      (.seq (.prim (.test rs b)) (.branch q y)) := by
  intro f g k j prev
  have hit := pick f g prev
  simp only [Prog.run,Prog.thenRun,sem]
  cases h : a.choose rs f <;> cases i : b.choose rs g <;>
    rw [h,i] at hit <;> first | contradiction | exact l _ _ _ _ hit | exact r _ _ _ _ hit

private def Equal (ns : Names) (a b : Block) :=
  a.exits = b.exits ∧ ∀ rs, Same ns (a.code rs) (b.code rs)

/-- Private scans extend the relation just for the nested body. -/
private def same (localVisits : Bool) (ns : Names) : (a b : Block) → Check (PLift (Equal ns a b))
  | .skip, .skip => return ⟨rfl,fun _ _ _ _ _ h => h⟩
  | .step x, .step y => do
    let ⟨exit,act⟩ ← action ns x y
    return ⟨exit,fun _ f g _ _ => act f g⟩
  | .call c, .call d => do
    let ⟨reader⟩ ← atom c.reader d.reader
    let ⟨dest⟩ ← lookup c.dest d.dest ns
    let ⟨law⟩ ← sameUnder ns c.func d.func c.args d.args
    return ⟨rfl,by
      intro rs f g k j h
      change Related ns (c.apply rs f) (d.apply rs g)
      rw [ReadCall.apply,ReadCall.apply,reader]
      exact h.write dest (law _ _ _ h.env)⟩
  | .seq x y, .seq a b => do
    let ⟨l⟩ ← same localVisits ns x a
    let ⟨r⟩ ← same localVisits ns y b
    return ⟨by simp [Block.exits,l.1,r.1],by
      intro rs
      rw [Block.code,Block.code,l.1]
      exact (l.2 rs).seq ((r.2 rs).guard _)⟩
  | .branch p x y, .branch q a b => do
    let ⟨pick⟩ ← test ns p q
    let ⟨l⟩ ← same localVisits ns x a
    let ⟨r⟩ ← same localVisits ns y b
    return ⟨by simp [Block.exits,l.1,r.1],by
      intro rs
      rw [Block.code,Block.code]
      exact branch rs (pick rs) (l.2 rs) (r.2 rs)⟩
  | .scan p x, .scan q y => do
    match localVisits, hp : p, hq : q with
    | true, .each i a, .each j b =>
      let ⟨reader⟩ ← atom i j
      let ⟨fresh⟩ ← LocalScan.apart ns a b
      let ⟨depth⟩ ← LocalScan.balanced x
      let ⟨exits,law⟩ ← same true ((a,b)::ns) x y
      return ⟨rfl, by subst j; rw [hp,hq]; exact LocalScan.run i fresh depth exits law⟩
    | _,_,_ =>
      let ⟨walk⟩ ← scan ns p q
      let ⟨r⟩ ← same localVisits ns x y
      return ⟨rfl,by
        intro rs
        rw [Block.code,Block.code,walk.visits,walk.inputs,r.1]
        apply Same.seq
        · intro f g _ _ h
          simp only [Prog.run,sem,Act.apply]
          rw [h.cursors]
          exact h.move _
        apply Same.seq
        · apply Same.loop
          apply Same.guard
          apply Same.seq
          · exact fun f g _ _ => walk.advance f g
          · exact r.2 rs
        · exact fun _ _ _ _ h => leave h⟩
  | _, _ => failure

/-- Reuse the same checked read and write discipline to show that a
block is insensitive to slots omitted from a frame relation. -/
def respects (ns : Names) (b : Block) : Check (PLift
    (∀ rs f g, Related ns f g → Related ns
      (((b.code rs).run sem f 0).1) (((b.code rs).run sem g 0).1))) := do
  let ⟨_,law⟩ ← same false ns b b
  return ⟨fun rs f g => law rs f g 0 0⟩

def result (f : Frame) : List Word × Word := (f.output.reverse,f.env "$result")

/-- A comparison may first simplify the terminal block if it proves
preservation of exactly the result observed by its caller. -/
abbrev Normalize {α : Type} (observe : List Word × Word → α) :=
  (b : Block) → Check {p : Block // ∀ rs f,
    observe (result (((b.code rs).run sem f 0).1)) =
    observe (result (((p.code rs).run sem f 0).1))}

private def CompareBlocks (a b : Func) (x y : Block) : Prop :=
  a.readers.length = b.readers.length ∧ a.params.length = b.params.length ∧
  ∀ rs args, result (((x.code rs).run sem (a.start rs args) 0).1) =
    result (((y.code rs).run sem (b.start rs args) 0).1)

private def verify (localVisits : Bool) (ns : Names) (a b : Func) (x y : Block) :
    Check (PLift (CompareBlocks a b x y)) := do
  let ⟨count,arity,init⟩ ← start ns a b
  let ⟨key⟩ ← lookup "$result" "$result" ns
  let ⟨_,left,right,_,law⟩ ← Polarity.compare (same localVisits ns) x y
  return ⟨count,arity,by
    intro rs args
    have done := law rs _ _ 0 0 (init rs args)
    change Polarity.result x rs (a.start rs args) 0 = Polarity.result y rs (b.start rs args) 0
    rw [left rs _ _,right rs _ _]
    exact Prod.ext (congrArg (fun sink : Sink => sink.data.reverse) done.sink)
      (done.env _ _ key)⟩

/-- Propose slot pairs from the two blocks being compared. An earlier
normalization may have removed some private writes. -/
private def pair (a b : Func) (x y : Block) (budget : Nat) :
    Except Unit (Option (PLift (CompareBlocks a b x y))) := do
  let some xs := bindings? x | throw ()
  let some ys := bindings? y | throw ()
  unless a.readers.length + a.params.length ≤ limit &&
      b.readers.length + b.params.length ≤ limit do throw ()
  let some (ns,fuel) := (propose a b xs ys).run budget | return none
  if let some (ok,_) := (verify false ns a b x y).run fuel then return some ok
  return ((verify true (LocalScan.hide x y ns) a b x y).run fuel).map Prod.fst

/-- A stream always starts outside a break. A conditional normalization
must preserve the caller's observation on that entire domain. -/
abbrev NormalizeLive {α : Type} (observe : List Word × Word → α) :=
  (b : Block) → Check {p : Block // ∀ rs f, f.stopped = false →
    observe (result (((b.code rs).run sem f 0).1)) =
    observe (result (((p.code rs).run sem f 0).1))}

def compareLive (a b : Func) (observe : List Word × Word → α) (normalize : NormalizeLive observe) :
    Except Unit (Option (PLift
      (a.readers.length = b.readers.length ∧ a.params.length = b.params.length ∧
        ∀ rs args, observe (a.run rs args) = observe (b.run rs args)))) := do
  let some _ := bindings? a.body | throw ()
  let some _ := bindings? b.body | throw ()
  let some (⟨x,hx⟩,left) := (normalize a.body).run limit | return none
  let some (⟨y,hy⟩,fuel) := (normalize b.body).run left | return none
  let some ⟨count,arity,law⟩ ← pair a b x y fuel | return none
  return some ⟨count,arity,fun rs args =>
    (hx rs (a.start rs args) rfl).trans ((congrArg observe (law rs args)).trans
      (hy rs (b.start rs args) rfl).symm)⟩

def compareBy (a b : Func) (observe : List Word × Word → α) (normalize : Normalize observe) :
    Except Unit (Option (PLift
      (a.readers.length = b.readers.length ∧ a.params.length = b.params.length ∧
        ∀ rs args, observe (a.run rs args) = observe (b.run rs args)))) :=
  compareLive a b observe fun p => do
    let ⟨q,h⟩ ← normalize p
    return ⟨q,fun rs f _ => h rs f⟩

/-- Raw stream callers can inspect the output even for a zero return.
A syntax limit failure rules out even the ordinary transducer fallback. -/
def compare (a b : Func) : Except Unit (Option (PLift
    (a.readers.length = b.readers.length ∧ a.params.length = b.params.length ∧
      ∀ rs args, a.run rs args = b.run rs args))) :=
  pair a b a.body b.body limit

/-- Callers requiring literal equality of both headers keep that stronger result. -/
def check? (a b : Func) : Option (PLift (a.readers = b.readers ∧ a.params = b.params ∧
    ∀ rs args, a.run rs args = b.run rs args)) := do
  let ⟨_,_,run⟩ ← (compare a b).toOption.join
  if h : a.readers = b.readers ∧ a.params = b.params then return ⟨h.1,h.2,run⟩
  else none

end Lorenz.Stream.Identity
