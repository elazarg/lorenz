import Lorenz.Wasm.Direct

/-!
# Execution and composition of direct word code

An instruction inside a label sees only the operands above that label.
A branch drops those operands. Crossing a label consumes one level of
its depth. At depth zero the branch exits an if or block, or resumes
a loop at its first instruction. Resuming does not re-charge the loop.

The interpreter uses fuel for recursion into a label and across a
back edge. The instruction count of a successful path always suffices
in the proofs below. It is the measured cost, independent of the fuel
used to obtain the result.
-/
namespace Lorenz.Wasm.Direct
open Prefix (combine)

abbrev Runner := List Op → State → Stack → Trace

private def tick (m : State) (s : Stack) : Trace :=
  some (.next m s,⟨1,s.length,0⟩)

private def resume (result : Bool) (s : Stack) : Flow → Option Flow
  | .next m cells =>
    if cells.length = result.toNat then some (.next m (cells ++ s)) else none
  | .jump m 0 => if result then none else some (.next m s)
  | .jump m (d+1) => some (.jump m d)
  | .returned v sent => some (.returned v sent)

def labelCost (s : Stack) (c : Cost) : Cost :=
  ⟨1+c.ops,s.length+c.stack,1+c.control⟩

private def enter (result : Bool) (s : Stack) (tr : Trace) : Trace := do
  let (out,c) ← tr
  return (← resume result s out,labelCost s c)

/-- One visit. In a continuation the inner execution already includes
the loop instruction, so its cost is counted just once in total. -/
private def visit (r : Runner) (body : List Op) (m : State) (s : Stack) : Trace := do
  let (out,c) ← r body m []
  match out with
  | .jump t 0 =>
    let (done,d) ← r [.loop body] t s
    return (done,combine ⟨c.ops,s.length+c.stack,1+c.control⟩ d)
  | _ => return (← resume false s out,labelCost s c)

/-- The only publication import accepts a pointer and a word count.
It reads the current memory, including all guest writes. -/
private def publish (pages : Nat) (host : Host) (m : State) (address count : Word)
    (s : Stack) : Trace :=
  if m.sent.isSome then none else
  if Fits pages address count then
    let payload := slice m.mem (address.toNat / 4) count.toNat
    tick {m with sent := some payload} (truth (host payload)::s)
  else none

def step (pages : Nat) (host : Host) (r : Runner) : Op → State → Stack → Trace
  | .const v, m, s => tick m (v::s)
  | .get i, m, s => tick m (m.env i::s)
  | .set i, m, v::s => tick {m with env := store m.env i v} s
  | .tee i, m, v::s => tick {m with env := store m.env i v} (v::s)
  | .eqz, m, v::s => tick m (truth (v == 0)::s)
  | .bin op, m, b::a::s => do tick m ((← op.apply a b)::s)
  | .select, m, test::b::a::s => tick m ((if test = 0 then b else a)::s)
  | .cond result yes no, m, test::s => enter result s (r (if test = 0 then no else yes) m [])
  | .ret, m, v::_ => some (.returned v m.sent,⟨1,0,0⟩)
  | .block body, m, s => enter false s (r body m [])
  | .loop body, m, s => visit r body m s
  | .br d, m, _ => some (.jump m d,⟨1,0,0⟩)
  | .brIf d, m, test::s =>
    if test = 0 then tick m s else some (.jump m d,⟨1,0,0⟩)
  | .load offset, m, addr::s => do
    let i ← index pages offset addr
    tick m (m.mem i::s)
  | .store offset, m, v::addr::s => do
    let i ← index pages offset addr
    tick {m with mem := store m.mem i v} s
  | .call 0, m, count::addr::s => publish pages host m addr count s
  | _, _, _ => none

private def follow (tr : Trace) (rest : State → Stack → Trace) : Trace := do
  let (out,c) ← tr
  match out with
  | .next t u =>
    let (done,d) ← rest t u
    return (done,combine c d)
  | _ => return (out,c)

private def straight (f : Op → State → Stack → Trace) : Runner
  | [], m, s => some (.next m s,⟨0,0,0⟩)
  | i::rest, m, s => follow (f i m s) (straight f rest)

def run : Nat → Nat → Host → Runner
  | 0, _, _, code, m, s => straight (fun _ _ _ => none) code m s
  | n+1, pages, host, code, m, s =>
    straight (step pages host (run n pages host)) code m s

/-- All sufficient amounts of recursion fuel give the same observation
and the same number of guest instructions and peak operands and labels. -/
def Runs (pages : Nat) (host : Host) (code : List Op) (m : State) (s : Stack)
    (out : Flow) (fee : Cost) : Prop :=
  ∀ fuel, fee.ops ≤ fuel → run fuel pages host code m s = some (out,fee)

private theorem follow_assoc (tr : Trace) (g h : State → Stack → Trace) :
    follow (follow tr g) h = follow tr (fun t u => follow (g t u) h) := by
  rcases tr with _ | ⟨out,c⟩
  · rfl
  cases out with
  | jump | returned => rfl
  | next t u =>
    simp only [follow,bind,Option.bind_some]
    cases g t u with
    | none => rfl
    | some z =>
      rcases z with ⟨out,d⟩
      cases out with
      | jump | returned => rfl
      | next b v =>
        cases hh : h b v <;> simp [hh,combine,Nat.add_assoc,Nat.max_assoc]

private theorem straight_append (f : Op → State → Stack → Trace)
    (x y : List Op) (m : State) (s : Stack) :
    straight f (x ++ y) m s = follow (straight f x m s) (straight f y) := by
  induction x generalizing m s with
  | nil =>
    cases h : straight f y m s <;> simp [follow,straight,h,combine]
  | cons i x ih =>
    rw [List.cons_append,straight,straight,follow_assoc]
    exact congrArg (follow (f i m s)) (funext fun t => funext fun u => ih t u)

private theorem append (fuel pages : Nat) (host : Host) (x y : List Op)
    (m : State) (s : Stack) :
    run fuel pages host (x ++ y) m s =
      follow (run fuel pages host x m s) (fun t u => run fuel pages host y t u) := by
  cases fuel <;> simp only [run,straight_append]

variable {pages : Nat} {host : Host} {x y : List Op} {m t : State} {s u : Stack}
  {a b : Cost} {out : Flow}

theorem Runs.nil (pages : Nat) (host : Host) (m : State) (s : Stack) :
    Runs pages host [] m s (.next m s) ⟨0,0,0⟩ := by
  rintro (_ | n) _ <;> rfl

theorem Runs.seq (h : Runs pages host x m s (.next t u) a)
    (k : Runs pages host y t u out b) :
    Runs pages host (x ++ y) m s out (combine a b) := by
  intro n hn
  change a.ops + b.ops ≤ n at hn
  rw [append,h n (by omega)]
  simp only [follow,bind,Option.bind_some,k n (by omega),pure]

theorem Runs.stops {v : Word} {sent : Option (List Word)}
    (h : Runs pages host x m s (.returned v sent) a) (y : List Op) :
    Runs pages host (x ++ y) m s (.returned v sent) a := by
  intro n hn
  rw [append,h n hn]
  rfl

theorem Runs.jumps {d : Nat} (h : Runs pages host x m s (.jump t d) a) (y : List Op) :
    Runs pages host (x ++ y) m s (.jump t d) a := by
  intro n hn
  rw [append,h n hn]
  rfl

theorem Runs.single {i : Op} (positive : 1 ≤ a.ops)
    (h : ∀ n, a.ops ≤ n+1 → step pages host (run n pages host) i m s = some (out,a)) :
    Runs pages host [i] m s out a := by
  rintro (_ | n) hn
  · omega
  rw [run,straight,h n hn]
  cases out <;> simp [follow,straight,combine]

theorem Runs.call {address count : Word} (ok : Fits pages address count)
    (host : Host) (env mem : Nat → Word) (s : Stack) :
    let payload := slice mem (address.toNat / 4) count.toNat
    Runs pages host [.call 0] ⟨env,mem,none⟩ (count::address::s)
      (.next ⟨env,mem,some payload⟩ (truth (host payload)::s)) ⟨1,s.length+1,0⟩ := by
  refine Runs.single (Nat.le_refl 1) fun _ _ => ?_
  simp [step,publish,ok,tick]

theorem Runs.cond {test : Word}
    (h : Runs pages host (if test = 0 then y else x) m [] (.next t []) a) :
    Runs pages host [.cond false x y] m [test] (.next t []) (labelCost [] a) := by
  refine Runs.single (by simp [labelCost]) fun n hn => ?_
  rw [step,h n (by simp only [labelCost] at hn; omega)]
  rfl

theorem Runs.cond_jump {test : Word} {d : Nat}
    (h : Runs pages host (if test = 0 then y else x) m [] (.jump t (d+1)) a) :
    Runs pages host [.cond false x y] m [test] (.jump t d) (labelCost [] a) := by
  refine Runs.single (by simp [labelCost]) fun n hn => ?_
  rw [step,h n (by simp only [labelCost] at hn; omega)]
  rfl

theorem Runs.block_exit (h : Runs pages host x m [] (.jump t 0) a) :
    Runs pages host [.block x] m [] (.next t []) (labelCost [] a) := by
  refine Runs.single (by simp [labelCost]) fun n hn => ?_
  rw [step,h n (by simp only [labelCost] at hn; omega)]
  rfl

theorem Runs.loop_exit {d : Nat} (h : Runs pages host x m [] (.jump t (d+1)) a) :
    Runs pages host [.loop x] m [] (.jump t d) (labelCost [] a) := by
  refine Runs.single (by simp [labelCost]) fun n hn => ?_
  rw [step,visit,h n (by simp only [labelCost] at hn; omega)]
  rfl

/-- A positive-length back edge funds the extra recursion depth.
The loop instruction itself is counted once across all visits. -/
theorem Runs.again (h : Runs pages host x m [] (.jump t 0) a)
    (k : Runs pages host [.loop x] t [] out (labelCost [] b)) (pos : 1 ≤ a.ops) :
    Runs pages host [.loop x] m [] out (labelCost [] (combine a b)) := by
  refine Runs.single (by simp [labelCost]) fun n hn => ?_
  simp only [labelCost,combine] at hn
  rw [step,visit,h n (by omega)]
  simp only [bind,Option.bind_some,k n (by simp only [labelCost]; omega),pure]
  simp only [combine,labelCost,List.length_nil,Option.some.injEq,Prod.mk.injEq,
    Cost.mk.injEq,true_and]
  omega

theorem Runs.br (pages : Nat) (host : Host) (m : State) (d : Nat) :
    Runs pages host [.br d] m [] (.jump m d) ⟨1,0,0⟩ :=
  Runs.single (Nat.le_refl 1) fun _ _ => rfl

theorem Runs.brIf (pages : Nat) (host : Host) (m : State) (d : Nat) (test : Bool) :
    Runs pages host [.brIf d] m [truth test]
      (if test then .jump m d else .next m []) ⟨1,0,0⟩ := by
  refine Runs.single (Nat.le_refl 1) fun _ _ => ?_
  cases test <;> rfl

theorem Runs.load {offset i : Nat} {addr : Word} (h : index pages offset addr = some i)
    (host : Host) (m : State) :
    Runs pages host [.load offset] m [addr] (.next m [m.mem i]) ⟨1,1,0⟩ := by
  refine Runs.single (Nat.le_refl 1) fun _ _ => ?_
  rw [step,h]
  rfl

theorem Runs.store {offset i : Nat} {addr : Word} (h : index pages offset addr = some i)
    (host : Host) (m : State) (v : Word) :
    Runs pages host [.store offset] m [v,addr]
      (.next {m with mem := Wasm.store m.mem i v} []) ⟨1,0,0⟩ := by
  refine Runs.single (Nat.le_refl 1) fun _ _ => ?_
  rw [step,h]
  rfl

theorem Runs.set (pages : Nat) (host : Host) (m : State) (i : Nat) (v : Word) :
    Runs pages host [.set i] m [v]
      (.next {m with env := Wasm.store m.env i v} []) ⟨1,0,0⟩ :=
  Runs.single (Nat.le_refl 1) fun _ _ => rfl

theorem Runs.tee (pages : Nat) (host : Host) (m : State) (i : Nat) (v : Word) :
    Runs pages host [.tee i] m [v]
      (.next {m with env := Wasm.store m.env i v} [v]) ⟨1,1,0⟩ :=
  Runs.single (Nat.le_refl 1) fun _ _ => rfl

theorem Runs.cond_value {test value : Word}
    (h : Runs pages host (if test = 0 then y else x) m [] (.next t [value]) a) :
    Runs pages host [.cond true x y] m [test] (.next t [value]) (labelCost [] a) := by
  refine Runs.single (by simp [labelCost]) fun n hn => ?_
  rw [step,h n (by simp only [labelCost] at hn; omega)]
  rfl

end Lorenz.Wasm.Direct
