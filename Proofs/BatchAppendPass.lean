import Proofs.Append
import Lorenz.Owner.Call

/-! Resolve the checked append procedure and measure its actual copy pass.
The projection retains the allocation decision and both dispatches. -/
namespace Lorenz.Library.BatchAppend.Pass
open Scalar Owner Fact

private def body : Stream.Block := .seq .skip (.step (.emit (.var "x")))

private def copy (xs : List Word) : Stream.Frame × Usage :=
  let block := Stream.Block.seq .skip (.scan (.each 0 "x") body)
  (block.code [xs]).run Stream.sem (Stream.Frame.start ["src"] [] [xs] []) 0

private def visit (rs : Stream.Readers) : Stream.Code :=
  .seq (.prim (.step (.advance (.each 0 "x")))) (body.code rs)

private theorem scanned (rs : Stream.Readers) (xs : List Word) (f : Stream.Frame) (k : Nat)
    (cursor : f.cursors = [(xs,[])]) :
    let t := Prog.iter ((visit rs).run Stream.sem) xs.length f k
    t.1.output = xs.reverse ++ f.output ∧ t.2 = Usage.tick (3 * xs.length) := by
  induction xs generalizing f k with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    let t := (visit rs).run Stream.sem f k
    have next : t.1.cursors = [(xs,[])] ∧ t.1.output = x :: f.output ∧
        t.2 = Usage.tick 3 := by
      have a : (Stream.Scan.each 0 "x").advance f =
          ({ f with cursors := [(xs,[])] } : Stream.Frame).write "x" x := by
        simp [Stream.Scan.advance,cursor]
      simp only [t,visit,Prog.run,Prog.thenRun,Stream.sem,Stream.Act.apply,a]
      exact ⟨rfl,f.sink.push_data x,rfl⟩
    obtain ⟨out,cost⟩ := ih t.1 (t.2.cells.remaining k) next.1
    rw [List.length_cons,Prog.iter,Prog.thenRun]
    dsimp only
    rw [out,cost,next.2.1,next.2.2]
    simp [Nat.mul_add,Nat.add_comm]

private theorem copied (xs : List Word) :
    (copy xs).1.output.reverse = xs ∧ (copy xs).2 = Usage.tick (3*xs.length+1) := by
  let f := { Stream.Frame.start ["src"] [] [xs] [] with cursors := [(xs,[])] }
  let t := Prog.iter ((visit [xs]).run Stream.sem) xs.length f 0
  obtain ⟨out,cost⟩ := scanned [xs] xs f 0 rfl
  change t.1.output.reverse = xs ∧
    Usage.zero.seq ((Usage.tick 1).seq (t.2.seq .zero)) = _
  change t.1.output = xs.reverse ++ [] at out
  change t.2 = _ at cost
  simp [out,cost,Nat.add_comm]

def buffer (xs : List Word) : Tree := .pair (.atom 0) (.words xs)

def tail (src : List Word) : Tree := .pair (buffer src) (.atom 0)

def input (dst src : List Word) : Tree := .pair (buffer dst) (tail src)

def project (p : Named.Procedure) (v : Tree) (s : Nat) : Option Observation := do
  let w ← p.invoke.owner?
  w.plan.eval v s

private def second (p : Plan) : Plan := .seq .swap (.seq (.first p) .swap)

/-- Remove the original spare snapshot and the unobserved stream result,
then tag the destination. No owner is released on either exit. -/
private def finish : Plan :=
  let clear := Plan.seq (second .erase) .skip
  let tag := fun p => Plan.seq .skip (.seq .skip (.first p))
  .branch (.seq (.seq (second clear) .erase) (tag .inl)) (.seq clear (tag .inr))

private def before (x : Option Observation) : Option Observation := do
  let (b,u) ← x
  return (b,Usage.zero.seq u)

private def close (s : Nat) (x : Observation) : Option Observation := do
  let (v,u) ← before (before (do
    let (a,w) ← some x
    let (b,y) ← finish.eval a (w.cells.remaining s)
    return (b,w.seq y)))
  return (v,u.invoke)

private theorem resolved : ∀ (dst src : List Word) (s : Nat),
    project Append.provider (input dst src) s =
    let t := copy src
    close s (Plan.produce dst 0 (.pair (.atom 0) (tail src))
      (t.1.output.reverse,t.1.env "$result") (2^32-1)
      ((Usage.tick 0).seq (.tick t.2.steps.peak)) s) := by
  kernel_rfl

private theorem close_left (s w : Nat) (dst rest : Tree) (u : Usage) (ok : u.Valid) :
    close s (.inl (.pair (.atom w) (.pair dst (.pair (.atom 0) rest))),u) =
      some (.pair (.inl dst) rest,u.invoke) := by
  change some (_, (Usage.zero.seq (Usage.zero.seq (u.seq .zero))).invoke) = _
  simp [ok]

private theorem close_right (s : Nat) (dst rest : Tree) (u : Usage) (ok : u.Valid) :
    close s (.inr (.pair dst (.pair (.atom 0) rest)),u) =
      some (.pair (.inr dst) rest,u.invoke) := by
  change some (_, (Usage.zero.seq (Usage.zero.seq (u.seq .zero))).invoke) = _
  simp [ok]

def pass (n : Nat) := Usage.tick (3*n+1)

def accepted (dst src : List Word) (spare : Nat) (fee : Usage) : Observation :=
  let words := Tree.pair (.atom spare) (.words (dst ++ src))
  let u := pass src.length
  (.pair (.inl words) (tail src),(u.seq (fee.seq u)).invoke.invoke)

def refused (dst src : List Word) : Observation :=
  let n := src.length
  let d := dst.length
  let fee : Usage := ⟨.ofGate (2+n+d) (n+d),.zero,.zero⟩
  (.pair (.inr (buffer dst)) (tail src),((pass n).seq fee).invoke.invoke)

def attempt (dst src : List Word) (free : Nat) : Observation :=
  let n := src.length
  let d := dst.length
  let cap := max (d+n) (2*d)
  if n = 0 then accepted dst src 0 (.tick (2+n))
  else if cap ≤ free then
    accepted dst src (cap-(d+n)) ⟨.ofGate (2+n+d) 0,.ofGate cap d,.zero⟩
  else refused dst src

theorem evaluated (dst src : List Word) (s : Nat) (small : src.length ≤ 4096) :
    project Append.provider (input dst src) s = some (attempt dst src s) := by
  have ok : src.length ≤ 2^32 - 1 ∧ src.length < 2^32 := by omega
  have tick : (copy src).2.steps.peak = 3*src.length+1 := by rw [(copied src).2]; rfl
  simp only [resolved,(copied src).1,tick,Usage.tick_zero,Usage.zero_seq,Plan.produce,ite_eq_left ok,
    attempt,Nat.add_zero,Nat.le_zero,Nat.zero_sub]
  split
  · rw [close_left]
    · rfl
    · exact ((Usage.valid_tick _).seq ((Usage.valid_tick _).seq (Usage.valid_tick _))).invoke
  split
  · rw [close_left]
    · rfl
    · apply Usage.Valid.invoke
      apply (Usage.valid_tick _).seq
      apply Usage.Valid.seq _ (Usage.valid_tick _)
      simp [Usage.Valid]
  · rw [close_right]
    · rfl
    · apply Usage.Valid.invoke
      apply (Usage.valid_tick _).seq
      simp [Usage.Valid]

end Lorenz.Library.BatchAppend.Pass
