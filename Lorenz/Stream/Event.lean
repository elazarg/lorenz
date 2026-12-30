import Lorenz.Loan.Pass
import Lorenz.Stream.Preserve

/-!
# One optional word per visit

Represent a stream visit by a register edit and two auxiliary words.
An absent emission and an emitted zero must be distinguishable. The
auxiliary names are local to the proof. They never reach the compiler.
-/
namespace Lorenz.Stream.Event
open Scalar
open Loan (Edit)

def present := "$event.present"
def value := "$event.value"

def normal (x : String) : Bool := x != present && x != value

def emitted (e : Env) : Option Word := if e present != 0 then some (e value) else none

private def Matches (e q : Env) := ∀ x, normal x → e x = q x

private def Pure (e : Expr) := ∀ a b, Matches a b → e.run a = e.run b

mutual

private def pure? : (e : Expr) → Option (PLift (Pure e))
  | .lit _ => some ⟨fun _ _ _ => rfl⟩
  | .var x =>
    if ok : normal x then some ⟨fun _ _ h => by rw [Expr.run,Expr.run,h x ok]⟩ else none
  | .unary op x => do
    let ⟨u⟩ ← pure? x
    return ⟨by intro a b h; rw [Expr.run,Expr.run,u a b h]⟩
  | .bin op x y => do
    let ⟨u⟩ ← pure? x
    let ⟨v⟩ ← pure? y
    return ⟨by intro a b h; rw [Expr.run,Expr.run,u a b h,v a b h]⟩
  | .select c x y => do
    let ⟨t⟩ ← pure? c
    let ⟨u⟩ ← pure? x
    let ⟨v⟩ ← pure? y
    return ⟨by intro a b h; rw [Expr.run,Expr.run,t a b h,u a b h,v a b h]⟩
  | .call f xs => do
    let ⟨u⟩ ← args? xs
    return ⟨by intro a b h; rw [Expr.run,Expr.run,u a b h]⟩

private def args? : (xs : Args) → Option (PLift (∀ a b, Matches a b → xs.run a = xs.run b))
  | .nil => some ⟨fun _ _ _ => rfl⟩
  | .cons x xs => do
    let ⟨u⟩ ← pure? x
    let ⟨v⟩ ← args? xs
    return ⟨by intro a b h; rw [Args.run,Args.run,u a b h,v a b h]⟩
end

private theorem equal {a b : Env} {e : Expr} (p : Pure e) (h : Matches a b) :
    e.eval a = e.eval b := congrArg Prod.fst (p _ _ h)

private structure View (base : List Word) (f : Frame) (q : Env) : Prop where
  regs : Matches f.env q
  words : f.output = (emitted q).toList ++ base

private structure Part (b : Block) where
  edit : Edit
  writes : Bool
  closed : b.exits = false
  run : ∀ (rs : Readers) (f : Frame) (k : Nat) (base : List Word) (q : Env),
    View base f q → (writes = true → emitted q = none) →
    let t := ((b.code rs).run sem f k).1
    let r := edit.apply q
    t.cursors = f.cursors ∧ View base t r ∧ (writes = false → emitted r = emitted q)

private def silent : Part .skip :=
  ⟨.skip,false,rfl,fun _ _ _ _ _ h _ => ⟨rfl,h,fun _ => rfl⟩⟩

private def assign (x : String) (e : Expr) (fresh : normal x) (p : Pure e) :
    Part (.step (.assign x e)) := by
  refine ⟨.assign x e,false,rfl,?_⟩
  intro rs f k base q h _
  simp only [normal,Bool.and_eq_true,bne_iff_ne] at fresh
  have keep : emitted (put q x (e.eval q)) = emitted q := by
    simp [emitted,put,Ne.symm fresh.1,Ne.symm fresh.2]
  refine ⟨rfl,⟨?_,?_⟩,fun _ => keep⟩
  · intro y ok
    change (f.write x (e.eval f.env)).env y = put q x (e.eval q) y
    rw [Frame.env_write,equal p h.regs,h.regs y ok]
    rfl
  · exact h.words.trans (congrArg (fun a => a.toList ++ base) keep.symm)

private def push (e : Expr) (p : Pure e) : Part (.step (.emit e)) := by
  refine ⟨.seq (.assign value e) (.assign present (.lit 1)),true,rfl,?_⟩
  intro rs f k base q h empty
  let r := put (put q value (e.eval q)) present 1
  have one : emitted r = some (e.eval q) := by
    simp [emitted,r,put,value,present]
  refine ⟨rfl,⟨?_,?_⟩,by simp⟩
  · intro y ok
    change f.env y = r y
    simp only [normal,Bool.and_eq_true,bne_iff_ne] at ok
    rw [h.regs y (by simpa [normal] using ok)]
    simp [r,put,ok]
  · change _ = (emitted r).toList ++ base
    rw [one]
    simp only [Block.code,Prog.run,sem,Act.apply,Fold.output_push,
      h.words,empty rfl,equal p h.regs]
    rfl

private def seq {a b : Block} (x : Part a) (y : Part b)
    (once : y.writes = true → x.writes = false) : Part (.seq a b) := by
  refine ⟨.seq x.edit y.edit,x.writes || y.writes,by simp [Block.exits,x.closed,y.closed],?_⟩
  intro rs f k base q h empty
  let left := (a.code rs).run sem f k
  obtain ⟨c,u,same⟩ := x.run rs f k base q h (fun w => empty (by simp [w]))
  obtain ⟨d,v,keep⟩ := y.run rs left.1 (left.2.cells.remaining k) base _ u
    (fun w => (same (once w)).trans (empty (by simp [w])))
  simp only [Block.code,guardRunning,x.closed,Bool.false_eq_true,ite_false,
    Prog.run,Prog.thenRun,Edit.apply]
  exact ⟨d.trans c,v,fun z => (keep (Bool.or_eq_false_iff.mp z).2).trans
    (same (Bool.or_eq_false_iff.mp z).1)⟩

private def branch {a b : Block} (e : Expr) (p : Pure e) (x : Part a) (y : Part b) :
    Part (.branch (.cond e) a b) := by
  refine ⟨.branch e x.edit y.edit,x.writes || y.writes,by simp [Block.exits,x.closed,y.closed],?_⟩
  intro rs f k base q h empty
  simp only [Block.code,Prog.run,Prog.thenRun,sem,Test.choose,Edit.apply,equal p h.regs]
  split
  · obtain ⟨c,u,same⟩ := x.run rs f ((Usage.tick (Test.cond e).cost).cells.remaining k)
      base q h (fun w => empty (by simp [w]))
    exact ⟨c,u,fun z => same (Bool.or_eq_false_iff.mp z).1⟩
  · obtain ⟨c,u,same⟩ := y.run rs f ((Usage.tick (Test.cond e).cost).cells.remaining k)
      base q h (fun w => empty (by simp [w]))
    exact ⟨c,u,fun z => same (Bool.or_eq_false_iff.mp z).2⟩

private def readPart? : (b : Block) → Option (Part b)
  | .skip => some silent
  | .step (.assign x e) => do
    if ok : normal x then return assign x e ok (← pure? e).down
    else none
  | .step (.emit e) => do return push e (← pure? e).down
  | .seq a b => do
    let x ← readPart? a
    let y ← readPart? b
    if once : y.writes = true → x.writes = false then some (seq x y once)
    else none
  | .branch (.cond e) a b => do
    return branch e (← pure? e).down (← readPart? a) (← readPart? b)
  | _ => none

def restored (old changed : Env) : Env :=
  fun key => if normal key then changed key else old key

/-- Exactly the stream's register changes and up to one extra word,
in reverse output order as used by the stream machine. -/
structure Visit (b : Block) where
  edit : Edit
  noBreak : b.exits = false
  run : ∀ (rs : Readers) (f : Frame) (k : Nat),
    let t := ((b.code rs).run sem f k).1
    let q := edit.apply f.env
    t.cursors = f.cursors ∧ t.output = (emitted q).toList ++ f.output ∧
      t.env = restored f.env q

private def reset : Edit := .seq (.assign present (.lit 0)) (.assign value (.lit 0))

def read? (b : Block) : Option (Visit b) := do
  let a ← readPart? b
  if free : b.preserves present ∧ b.preserves value then
    return ⟨.seq reset a.edit,a.closed,by
      intro rs f k
      let q := put (put f.env present 0) value 0
      have empty : emitted q = none := by simp [emitted,q,put,value,present]
      have start : View f.output f q := by
        refine ⟨?_,by simp [empty]⟩
        intro x ok
        simp only [normal,Bool.and_eq_true,bne_iff_ne] at ok
        simp [q,put,ok]
      obtain ⟨c,v,_⟩ := a.run rs f k _ _ start (fun _ => empty)
      refine ⟨c,v.words,?_⟩
      funext x
      unfold restored
      split
      · exact v.regs _ (by assumption)
      · rename_i other
        rw [Fold.exec_eq]
        apply b.env_eq
        simp [normal] at other
        by_cases hx : x = present
        · exact hx.symm ▸ free.1
        · rw [other hx]
          exact free.2⟩
  else none

abbrev State := Env × List Word

variable {b : Block} (v : Visit b)

def Visit.step (key : String) (s : State) (w : Word) : State :=
  let initial := put s.1 key w
  let q := v.edit.apply initial
  (restored initial q,(emitted q).toList ++ s.2)

theorem Visit.scan (xs : List Word) (key : String) (f : Frame) :
    let t := Fold.exec [xs] (.scan (.each 0 key) b) f
    (t.env,t.output) = xs.foldl (v.step key) (f.env,f.output) := by
  have stepOk : Fold.Implements [xs] key b Prod.mk (v.step key) := by
    intro g w k
    obtain ⟨c,o,env⟩ := v.run [xs] (g.write key w) k
    simp only [Fold.observe,step,env,o,c,Edit.frame_put,Fold.output_write,Fold.cursors_write]
    exact ⟨trivial,trivial⟩
  exact Fold.scanned stepOk v.noBreak 0 f 0

end Lorenz.Stream.Event
