import Lorenz.Stream.Constants
import Lorenz.ScalarSize

/-!
# Reversing private flag polarity for comparison

A slot may start with any word. A literal write establishes that the new
slot is exactly the old slot's zero test. Until then even a zero test is
unsafe to replace. Other reads of the slot, including uses by an index
or an argument, prevent this change. Only the comparison sees the rewrite.
-/
namespace Lorenz.Stream.Polarity
open Scalar

private structure Mirror (key : String) (ready : Bool) (f g : Frame) : Prop where
  env : ∀ x, x ≠ key → f.env x = g.env x
  flagged : ready = true → flag (f.env key == 0) = g.env key
  sink : f.sink = g.sink
  cursors : f.cursors = g.cursors
  stopped : f.stopped = g.stopped

variable {key x : String} {i j d : Bool} {f g : Frame}

private theorem Mirror.forget (h : Mirror key i f g) (le : j = true → i = true) :
    Mirror key j f g :=
  ⟨h.env,h.flagged ∘ le,h.sink,h.cursors,h.stopped⟩

private theorem Mirror.write (h : Mirror key i f g) (ne : x ≠ key) {a b : Word} (eq : a = b) :
    Mirror key i (f.write x a) (g.write x b) := by
  refine ⟨?_,?_,h.sink,h.cursors,h.stopped⟩
  · intro y other
    simp only [Frame.env_write,eq,h.env _ other]
  · simpa only [Frame.env_write,ite_eq_right (Ne.symm ne)] using h.flagged

private theorem Mirror.set (h : Mirror key i f g) (w : Word) :
    Mirror key true (f.write key w) (g.write key (flag (w == 0))) := by
  refine ⟨?_,?_,h.sink,h.cursors,h.stopped⟩
  · intro y other
    simp only [Frame.env_write,ite_eq_right other,h.env y other]
  · simp [Frame.env_write]

private theorem Mirror.move (h : Mirror key i f g) (cs : List (List Word × List Word)) :
    Mirror key i {f with cursors := cs} {g with cursors := cs} :=
  ⟨h.env,h.flagged,h.sink,rfl,h.stopped⟩

private theorem Mirror.supply (h : Mirror key i f g) {s t : Sink} (eq : s = t) :
    Mirror key i {f with sink := s} {g with sink := t} :=
  ⟨h.env,h.flagged,eq,h.cursors,h.stopped⟩

private def other (key x : String) : Check (PLift (x ≠ key)) :=
  if h : x ≠ key then return ⟨h⟩ else failure

-- Debit the full expanded expression before the dependency check, including
-- arguments of resolved scalar helpers. Never inspect their private frames.
private def clear (key : String) (e : Expr) : Check (PLift (Prefix.independent key e = true)) := do
  e.visitTree
  if h : Prefix.independent key e then return ⟨h⟩ else failure

private def advance (key : String) : (s : Scan) → Check (PLift
    (∀ i f g, Mirror key i f g → Mirror key i (s.advance f) (s.advance g)))
  | .rows .. => return ⟨by intro i f g h; simpa using h⟩
  | .times _ => return ⟨by
    intro i f g h
    cases c : f.cursors <;> simpa [Scan.advance,← h.cursors,c] using h⟩
  | .each _ x => do
    let ⟨a⟩ ← other key x
    return ⟨by
      intro i f g h
      cases c : f.cursors with
      | nil => simpa [Scan.advance,← h.cursors,c] using h
      | cons pair rest =>
        simp [Scan.advance,← h.cursors,c]
        exact (h.move _).write a rfl⟩
  | .zip _ _ x y => do
    let ⟨a⟩ ← other key x
    let ⟨b⟩ ← other key y
    return ⟨by
      intro i f g h
      cases c : f.cursors with
      | nil => simpa [Scan.advance,← h.cursors,c] using h
      | cons pair rest =>
        simp [Scan.advance,← h.cursors,c]
        exact ((h.move _).write a rfl).write b rfl⟩
  | .merge _ _ x y p z => do
    let ⟨a⟩ ← other key x
    let ⟨b⟩ ← other key y
    let ⟨dest⟩ ← other key z
    let ⟨test⟩ ← clear key p
    return ⟨by
      intro i f g h
      cases c : f.cursors with
      | nil => simpa [Scan.advance,← h.cursors,c] using h
      | cons pair rest =>
        have heads := (h.write a (rfl : pair.1.head?.getD 0#32 = _)).write b
          (rfl : pair.2.head?.getD 0#32 = _)
        simp [Scan.advance,← h.cursors,c,Prefix.independent_eval test heads.env]
        split <;> exact (h.move _).write dest rfl⟩

private abbrev Program := Prog Op Frame Frame

private def Sim (key : String) (before after : Bool) (p q : Program) :=
  ∀ f g k n, Mirror key before f g → Mirror key after (p.run sem f k).1 (q.run sem g n).1

variable {p q u v : Program}

private theorem Sim.seq (a : Sim key i j p q) (b : Sim key j d u v) :
    Sim key i d (.seq p u) (.seq q v) := by
  intro f g k n h
  simp only [Prog.run,Prog.thenRun]
  exact b _ _ _ _ (a _ _ _ _ h)

private theorem Sim.guard (a : Sim key i i p q) (exits : Bool) :
    Sim key i i (guardRunning exits p) (guardRunning exits q) := by
  intro f g k n h
  rw [guardRunning_run,guardRunning_run,h.stopped]
  split
  · exact h
  · exact a _ _ _ _ h

private theorem Sim.loop (a : Sim key i i p q) (n : Nat) :
    Sim key i i (.loop n p) (.loop n q) := by
  induction n with
  | zero => exact fun _ _ _ _ h => h
  | succ n ih => exact a.seq ih

-- A break can skip the initializer and all its subsequent uses. Only
-- require newly established facts on paths that reach the continuation.
-- Previously established facts must survive even a break, as a scan
-- consumes the stop marker before returning to its caller.
private structure Post (key : String) (before after exits : Bool) (f g : Frame) : Prop where
  base : Mirror key before f g
  next : ¬(exits && f.stopped) → Mirror key after f g

private theorem Post.weaken {ex more : Bool} (h : Post key i j ex f g)
    (le : d = true → j = true) (exit : ex = true → more = true) : Post key i d more f g :=
  ⟨h.base,fun live => (h.next (by
    intro stop
    obtain ⟨exits,halt⟩ := Bool.and_eq_true_iff.mp stop
    exact live (Bool.and_eq_true_iff.mpr ⟨exit exits,halt⟩))).forget le⟩

private structure Change (key : String) (ready : Bool) (a : Block) where
  body : Block
  after : Bool
  keeps : ready = true → after = true
  exits : a.exits = body.exits
  law : ∀ rs f g k n, Mirror key ready f g →
    Post key ready after a.exits ((a.code rs).run sem f k).1 ((body.code rs).run sem g n).1

private def stable (a b : Block) (eq : a.exits = b.exits)
    (law : ∀ rs, Sim key i i (a.code rs) (b.code rs)) : Change key i a :=
  ⟨b,i,id,eq,fun rs f g k n h =>
    let kept := law rs f g k n h
    ⟨kept,fun _ => kept⟩⟩

private def unchanged (a : Block) (law : ∀ rs, Sim key i i (a.code rs) (a.code rs)) :
    Change key i a := stable a a rfl law

private def step (key : String) (i : Bool) : (a : Act) → Check (Change key i (.step a))
  | .assign x e => do
    if same : x = key then
      match he : e with
      | .lit w =>
        return ⟨.step (.assign key (.lit (flag (w == 0)))),true,fun _ => rfl,rfl,by
          subst x
          rw [he]
          exact fun _ _ _ _ _ h => ⟨(h.set w).forget (fun _ => rfl),fun _ => h.set w⟩⟩
      | _ => failure
    else
      let ⟨free⟩ ← clear key e
      return unchanged _ (fun _ _ _ _ _ h => h.write same (Prefix.independent_eval free h.env))
  | .emit e => do
    let ⟨free⟩ ← clear key e
    return unchanged _ (fun _ _ _ _ _ h => h.supply (by rw [h.sink,Prefix.independent_eval free h.env]))
  | .finish e => do
    let ⟨free⟩ ← clear key e
    return unchanged _ (fun _ _ _ _ _ h => h.supply (by rw [h.sink,Prefix.independent_eval free h.env]))
  | .countDown x => do
    let ⟨ne⟩ ← other key x
    return unchanged _ (by
      intro rs f g k n h
      simp only [Block.code,Prog.run,sem,Act.apply,h.env _ ne]
      split
      · exact ⟨h.env,h.flagged,h.sink,h.cursors,rfl⟩
      · exact h.write ne rfl)
  | .update idx old val hit => do
    let ⟨a⟩ ← other key old
    let ⟨b⟩ ← other key hit
    let ⟨index⟩ ← clear key idx
    let ⟨value⟩ ← clear key val
    return unchanged _ (by
      intro rs f g k n h
      simp only [Block.code,Prog.run,sem,Act.apply,Prefix.independent_eval index h.env,h.sink]
      split
      · exact h.write b rfl
      · rename_i w _
        have prev := h.write a (rfl : w = _)
        exact (prev.supply (by rw [Prefix.independent_eval value prev.env])).write b rfl)
  | .advance s => do
    let ⟨law⟩ ← advance key s
    return unchanged _ (fun _ _ _ _ _ => law _ _ _)
  | .stop => return unchanged _ (fun _ _ _ _ _ h => ⟨h.env,h.flagged,h.sink,h.cursors,rfl⟩)
  | .enter inputs => return unchanged _ (fun _ _ _ _ _ h =>
      ⟨h.env,h.flagged,h.sink,congrArg (List.cons inputs) h.cursors,h.stopped⟩)
  | .leave => return unchanged _ (fun _ _ _ _ _ h =>
      ⟨h.env,h.flagged,h.sink,congrArg List.tail h.cursors,rfl⟩)

private def negative : (e : Expr) → Option {x : String // ∀ env, e.eval env = flag (env x == 0)}
  | .unary .not (.var x) | .bin .eq (.var x) (.lit 0) => some ⟨x,fun _ => rfl⟩
  | .bin .eq (.lit 0) (.var x) => some ⟨x,by
      intro env
      change flag (0 == env x) = _
      rw [Bool.beq_comm]⟩
  | _ => none

private def Choice (key : String) (ready : Bool) : Sum Frame Frame → Sum Frame Frame → Prop
  | .inl f, .inl g | .inr f, .inr g => Mirror key ready f g
  | _,_ => False

private def test (key : String) (i : Bool) : (a : Test) → Check {b : Test //
    ∀ rs f g, Mirror key i f g → Choice key i (a.choose rs f) (b.choose rs g)}
  | .running => return ⟨.running,by
      intro rs f g h
      rw [Test.choose,Test.choose,h.stopped]
      split <;> exact h⟩
  | .probe r e x => do
    let ⟨ne⟩ ← other key x
    let ⟨free⟩ ← clear key e
    return ⟨.probe r e x,by
      intro rs f g h
      rw [Test.choose,Test.choose,Prefix.independent_eval free h.env]
      split
      · exact h.write ne rfl
      · exact h⟩
  | .cond e => do
    if let some ⟨x,law⟩ := negative e then
      if eq : x = key ∧ i = true then
        return ⟨.cond (.var key),by
          intro rs f g h
          rw [Test.choose,Test.choose,law,eq.1,h.flagged eq.2]
          change Choice key i (if g.env key != 0 then _ else _) (if g.env key != 0 then _ else _)
          split <;> exact h⟩
    let ⟨free⟩ ← clear key e
    return ⟨.cond e,by
      intro rs f g h
      rw [Test.choose,Test.choose,Prefix.independent_eval free h.env]
      split <;> exact h⟩

private def args (key : String) : (xs : Args) → Check (PLift
    (∀ i f g, Mirror key i f g → (xs.run f.env).1 = (xs.run g.env).1))
  | .nil => return ⟨fun _ _ _ _ => rfl⟩
  | .cons e xs => do
    let ⟨free⟩ ← clear key e
    let ⟨rest⟩ ← args key xs
    return ⟨by
      intro i f g h
      change e.eval f.env :: (xs.run f.env).1 = _
      rw [Prefix.independent_eval free h.env,rest _ _ _ h]
      rfl⟩

private def sequence {a b : Block} (l : Change key i a) (r : Change key l.after b) :
    Change key i (.seq a b) :=
  ⟨.seq l.body r.body,r.after,r.keeps ∘ l.keeps,
   by simp only [Block.exits,l.exits,r.exits],by
    intro rs f g k n prev
    have mid := l.law rs f g k n prev
    simp only [Block.code,← l.exits,Prog.run,Prog.thenRun,guardRunning_run,← mid.base.stopped]
    split
    · rename_i stop
      obtain ⟨ex,halt⟩ := Bool.and_eq_true_iff.mp stop
      exact ⟨mid.base,fun live => False.elim (live (by simp [Block.exits,ex,halt]))⟩
    · rename_i cont
      have endState := r.law rs _ _ (((a.code rs).run sem f k).2.cells.remaining k)
        (((l.body.code rs).run sem g n).2.cells.remaining n) (mid.next cont)
      refine ⟨endState.base.forget l.keeps,fun live => endState.next ?_⟩
      intro stop
      obtain ⟨ex,halt⟩ := Bool.and_eq_true_iff.mp stop
      exact live (by simp [Block.exits,ex,halt])⟩

-- Keep a new fact after a branch only if both arms establish it. A scan
-- can make zero visits, so it returns only facts already true at entry.
private def rewrite (key : String) (i : Bool) : (a : Block) → Check (Change key i a)
  | .skip => do visit; return unchanged _ (fun _ _ _ _ _ h => h)
  | .call c => do
    visit
    let ⟨dest⟩ ← other key c.dest
    let ⟨same⟩ ← args key c.args
    return unchanged _ (by
      intro rs f g k n h
      change Mirror key i (c.apply rs f) (c.apply rs g)
      rw [ReadCall.apply,ReadCall.apply,same _ _ _ h]
      exact h.write dest rfl)
  | .step a => do visit; step key i a
  | .seq x y => do
    visit
    let left ← rewrite key i x
    let right ← rewrite key left.after y
    return sequence left right
  | .branch cond x y => do
    visit
    let ⟨out,pick⟩ ← test key i cond
    let l ← rewrite key i x
    let r ← rewrite key i y
    return ⟨.branch out l.body r.body,l.after && r.after,
      fun h => Bool.and_eq_true_iff.mpr ⟨l.keeps h,r.keeps h⟩,
      by simp only [Block.exits,l.exits,r.exits],by
        intro rs f g k n prev
        have hit := pick rs f g prev
        simp only [Block.code,Prog.run,Prog.thenRun,sem]
        cases h : cond.choose rs f <;> cases t : out.choose rs g <;> rw [h,t] at hit
        · exact (l.law rs _ _ _ _ hit).weaken (fun ok => (Bool.and_eq_true_iff.mp ok).1)
            (fun ex => by simp [Block.exits,ex])
        · contradiction
        · contradiction
        · exact (r.law rs _ _ _ _ hit).weaken (fun ok => (Bool.and_eq_true_iff.mp ok).2)
            (fun ex => by simp [Block.exits,ex])⟩
  | .scan s b => do
    visit
    let ⟨next⟩ ← advance key s
    let r ← rewrite key i b
    return stable _ (.scan s r.body) rfl (by
      intro rs
      rw [Block.code,Block.code,r.exits]
      apply Sim.seq
      · exact fun _ _ _ _ h => ⟨h.env,h.flagged,h.sink,congrArg (List.cons (s.inputs rs)) h.cursors,h.stopped⟩
      apply Sim.seq
      · apply Sim.loop
        apply Sim.guard
        apply Sim.seq
        · exact fun f g _ _ => next _ f g
        · exact fun f g k n h => (r.law rs f g k n h).base
      · exact fun _ _ _ _ h => ⟨h.env,h.flagged,h.sink,congrArg List.tail h.cursors,rfl⟩)

-- Syntactic proposals affect only which slots to try. A mistaken pairing
-- cannot bypass either the unary proof above or the subsequent comparison.
private def positive : Expr → Bool
  | .var _ | .bin .ne (.var _) (.lit 0) | .bin .ne (.lit 0) (.var _) => true
  | _ => false

private def suggest (a b : Test) (keys : List String) : Check (List String) := do
  let .cond x := a | return keys
  let .cond y := b | return keys
  unless positive y do return keys
  let some ⟨name,_⟩ := negative x | return keys
  for k in keys do
    visit
    if k == name then return keys
  return name :: keys

private def keys (a b : Block) (acc : List String) : Check (List String) := do
  visit
  match a,b with
  | .seq x y,.seq p q => keys y q (← keys x p acc)
  | .branch s x y,.branch t p q => keys y q (← keys x p (← suggest s t acc))
  | .scan _ x,.scan _ y => keys x y acc
  | _,_ => return acc

/-- The public observation of a body, including a payload on an invalid
return. The argument list and the initial values of all slots are arbitrary. -/
def result (a : Block) (rs : Readers) (f : Frame) (k : Nat) :=
  let t := ((a.code rs).run sem f k).1
  (t.output.reverse,t.env "$result")

private def Equivalent (a b : Block) := ∀ rs f k, result a rs f k = result b rs f k

private def normalize (a : Block) :
    List String → Check {b : Block // Equivalent a b}
  | [] => return ⟨a,fun _ _ _ => rfl⟩
  | key :: rest => do
    let ⟨ne⟩ ← other key "$result"
    let t ← rewrite key false a
    let ⟨b,next⟩ ← normalize t.body rest
    return ⟨b,by
      intro rs f k
      rw [← next]
      have h := (t.law rs f f k k ⟨fun _ _ => rfl,by simp,rfl,rfl,rfl⟩).base
      exact Prod.ext (congrArg (fun s : Sink => s.data.reverse) h.sink)
        (h.env _ ne)⟩

/-- Try the existing comparison first. Give the optional second attempt
one shared budget for proposals, each rewrite and the final comparison.
Rewriting can only shrink syntax and leaves the binding order intact. -/
def compare {R : Block → Block → Prop} (check : (a b : Block) → Check (PLift (R a b)))
    (a b : Block) : Check {t : Block × Block //
      Equivalent a t.1 ∧ Equivalent b t.2 ∧ R t.1 t.2} :=
  (do
    let ⟨law⟩ ← check a b
    return ⟨(a,b),fun _ _ _ => rfl,fun _ _ _ => rfl,law⟩) <|> do
      let xs ← keys a b []
      let ys ← keys b a []
      if xs.isEmpty && ys.isEmpty then failure
      let ⟨x,hx⟩ ← normalize a xs
      let ⟨y,hy⟩ ← normalize b ys
      let ⟨law⟩ ← check x y
      return ⟨(x,y),hx,hy,law⟩

end Lorenz.Stream.Polarity
