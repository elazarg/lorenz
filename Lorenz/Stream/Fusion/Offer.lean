import Lorenz.Stream.Fusion.Rows

/-!
# The terminal observation

A successful return can be inspected by an explicit condition. It
must ignore the private validation slots and must reject zero. A
failed visit may leave an arbitrary prefix of uncommitted data.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)
namespace Rule

variable (r : Rule)

def RejectsZero (test : Expr) : Prop := ∀ env, env "$result" = 0 → test.eval env = 0

def see (test : Expr) (f : Frame) : Option (List Word) :=
  if test.eval f.env != 0 then some f.sink.data.reverse else none

def output (test : Expr) (f : Frame) := see test (f.write "$result" (f.env r.valid))

def Public (test : Expr) : Prop :=
  ∀ l w, Agree r.hidden l w → (test.eval l != 0) = (test.eval w != 0)

private def decode (test : Expr) (start acc : Frame) :=
  see test (acc.write "$result" (start.env r.valid))

private def serve (rs : Readers) (p : Block) (f : Frame) :=
  if f.env r.valid != 0 then exec rs p f else f

variable {r} {test : Expr} {f start acc : Frame} {v : Bool}

private theorem Tracks.decode (h : r.Tracks start v acc f.env f.sink)
    (safe : RejectsZero test) (publicTest : r.Public test) :
    r.output test f = (Validation.observe (v,acc)).bind (r.decode test start) := by
  unfold output Rule.decode see
  cases v with
  | false =>
    have zero := h.valid
    simp at zero
    have no := safe (f.write "$result" (f.env r.valid)).env (by simp [Frame.env_write,zero])
    simp [no,Validation.observe]
  | true =>
    have eq := h.original rfl
    have testEq := publicTest (f.write "$result" (f.env r.valid)).env
        (acc.write "$result" (start.env r.valid)).env (by
      intro k out
      rw [Frame.env_write,Frame.env_write,eq,h.rest k out])
    rw [testEq,sink_write,h.words]
    rfl

variable {ι : Type} {p : Mode → Block} {rs : Readers}
  {advance : ι → ι} {read : ι → List Word} {n : Nat} {i : ι}

private theorem Runs.serve (scan : r.Runs rs p advance read n i) (safe : RejectsZero test)
    (publicTest : r.Public test) (m : Mode) (live : f.stopped = false)
    (h : r.Tracks start v acc f.env f.sink) :
    r.output test (r.serve rs (p m) f) =
      (if v then Validation.observe (r.pass rs start m advance read n i (v,acc))
       else none).bind (r.decode test start) := by
  unfold Rule.serve
  rw [h.valid]
  cases v with
  | false => exact h.decode safe publicTest
  | true => exact (scan m start f true acc live h).1.decode safe publicTest

theorem Runs.hoist (scan : r.Runs rs p advance read n i) (safe : RejectsZero test)
    (publicTest : r.Public test) (live : f.stopped = false) :
    r.output test (r.serve rs (p .fused) f) =
      r.output test (r.serve rs (p .process) (exec rs (p .check) f)) := by
  have first := r.initial f
  have checked := scan .check f f _ _ live first
  rw [scan.serve safe publicTest .fused live first,
    scan.serve safe publicTest .process checked.2 checked.1]
  have law := Validation.hoist advance (fun j => r.bad f (read j))
    (fun j => r.update rs (read j)) n i (f.env r.valid != 0,f)
  exact congrArg (fun answer => Option.bind answer (r.decode test f)) law

def tail (valid : String) (guard : Expr) (prior process : Block) : Block :=
  let gate := Block.branch (.cond guard) (.seq .skip process) .skip
  .seq (.seq prior gate) (.step (.assign "$result" (.var valid)))

def Guard (r : Rule) (guard : Expr) : Prop :=
  ∀ env, (guard.eval env != 0) = (env r.valid != 0)

private theorem terminal {prior process : Block} {guard : Expr}
    (check : r.Guard guard) (closed : prior.exits = false) (body : process.exits = false)
    (test : Expr) (rs : Readers) (f : Frame) :
    see test (exec rs (tail r.valid guard prior process) f) =
      r.output test (r.serve rs process (exec rs prior f)) := by
  simp only [tail,exec_seq,closed,Block.exits,body,Bool.false_or,Bool.false_and,
    Bool.false_eq_true,ite_false,exec_if,check _,exec_skip]
  rfl

/-- Compare the complete terminal blocks for every live entry frame.
The shape guard, if present, is outside this terminal block. -/
theorem Runs.terminal_eq (scan : r.Runs rs p advance read n i) (safe : RejectsZero test)
    (pub : r.Public test) {guard : Expr} (check : r.Guard guard) {prior : Block}
    (closed : prior.exits = false) (exits : ∀ m, (p m).exits = false) (live : f.stopped = false) :
    see test (exec rs (tail r.valid guard (prior.seq (p .check)) (p .process)) f) =
    see test (exec rs (tail r.valid guard prior (p .fused)) f) := by
  have both : (prior.seq (p .check)).exits = false := by simp [Block.exits,closed,exits]
  rw [terminal check both (exits .process),terminal check closed (exits .fused)]
  simp only [exec_seq,closed,Bool.false_and,Bool.false_eq_true,ite_false]
  exact (scan.hoist safe pub (liveAfter closed live rs)).symm

end Rule
end Lorenz.Stream.Fusion
