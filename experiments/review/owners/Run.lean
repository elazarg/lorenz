import Lorenz.Owner
import Lorenz.Project
import Lorenz.Conservation
import Lorenz.Evaluate
import Lorenz.CLI

/-!
Run from the repository root with
  LEAN_NUM_THREADS=1 lake env lean --run experiments/review/owners/Run.lean lib/insert.lorlib insort_right 1,6 50 7 2 4
or supply just the library and send one PROC CSV STEPS TOTAL_CELLS FRAMES [WORD ...] per line.
By default the caller pays for a fresh, exactly sized array via newBuffer, reserve and
write. Prefix a request with --resume SPARE to supply an already live array with
that many unused cells. Word parameters are supplied by value. Host I/O is outside
the model. The result remains live. The caller owns the entire returned capacity.
-/
namespace Owner
open Lorenz Lorenz.Named Lorenz.Store

open Lorenz.Owner (stage hold)

abbrev Packed (fs : Fields) (n cells : Nat) :=
  {x : Value fs // (layout fs).measure.size x = n ∧ (layout fs).measure.cells x = cells}

private def packWords : (fs : Fields) → List Word → Except String (Packed fs 0 0)
  | [], [] => .ok ⟨(),rfl,rfl⟩
  | (_, .word)::fs, w::ws => do
    let ⟨v,h,g⟩ ← packWords fs ws
    return ⟨(w,v), by change 0 + _ = 0; rw [h], by change 0 + _ = 0; rw [g]⟩
  | _, _ => .error "expected one word per remaining parameter"

def pack : (fs : Fields) → (xs : List Word) → List Word → (spare : Nat) →
    Except String (Packed fs xs.length (xs.length + spare + 1))
  | (_, .buffer)::fs, xs, ws, spare => do
    let ⟨v,h,g⟩ ← packWords fs ws
    let buf : Buffer := ⟨xs,xs.length + spare,Nat.le_add_right ..⟩
    return ⟨(buf,v), by change xs.length + _ = _; rw [h, Nat.add_zero],
      by change 1 + (xs.length + spare) + _ = _; rw [g, Nat.add_zero, Nat.add_comm]⟩
  | _, _, _, _ => .error "expected an array as first parameter"

def prior (n : Nat) : Option Nat → Usage
  | none => stage n
  | some spare => hold (n + spare)

inductive Tag where | array | left | right

abbrev Read (fs : Fields) := (x : Value fs) → Tag × {b : Buffer //
  (layout fs).measure.cells x = b.cells}

def unpack : (fs : Fields) → Except String (Read fs)
  | [(_, .buffer)] => .ok fun (b,_) => (.array,⟨b,rfl⟩)
  | [(_, .sum .buffer .buffer)] => .ok fun
    | (.inl b,_) => (.left,⟨b,rfl⟩)
    | (.inr b,_) => (.right,⟨b,rfl⟩)
  | _ => .error "expected one array or (array | array) result"

/-- Neither arm leaks cells. Check the cost against the same public and linked
quotes as a regular procedure call, with the staging gate paid separately. -/
theorem charged (p : Procedure) {n s : Nat} (resume : Option Nat)
    (x : Packed p.params n (n + resume.getD 0 + 1))
    (read : Read p.body.ys) (r : Evaluate.Receipt (.call p.body.code.code) x.val s) :
    let u := (prior n resume).seq r.out.2
    u.cells.net = (read r.out.1).2.val.cells ∧ u.frames.net = 0 ∧
    r.out.2.Le (p.quote n) ∧ r.out.2.Fits (p.bill.budget n) := by
  have bounded := p.sound x.val s n (Nat.le_of_eq x.property.1)
  have shaped := p.body.code.shaped .original
  rw [p.body.code.original] at shaped
  have balanced := (Static.Shape.call shaped).balanced x.val s
  rw [r.exactRun] at bounded balanced
  refine ⟨?_, ?_, bounded, (p.quote_fits n).mono bounded⟩
  · cases resume <;> simpa only [x.property.2, (read r.out.1).2.property, prior, Option.getD,
      Nat.add_zero, stage, hold, Usage.seq, Demand.seq,
      Demand.ofGate, Int.ofNat_zero, Int.sub_zero] using balanced.1
  · cases resume <;> simpa only [prior, stage, hold, Usage.seq, Demand.seq, Demand.zero, Int.zero_add]
      using balanced.2.1

/-- On an admitted request, next is an exclusive limit for replay of the *same*
typed result (including spare space) and resource charges, with unchanged steps and frames. -/
theorem replay {p : Prog Op α β} {a : α} {s n k : Nat}
    (r : Evaluate.Funded p a s (.budget n k)) (extra : Nat)
    (within : ∀ d, jump r.log = some d → extra < d) :
    p.admit sem a ⟨n, s + extra, k⟩ = some r.out := by
  have safe : SafeUntil r.log extra := by
    cases h : jump r.log with
    | none => exact (jump_none h).safe _
    | some d => exact jump_some h (within d h)
  rw [← r.exactLog] at safe
  have same := (interval p a (Nat.le_add_right s extra) (by simpa using safe)).1
  exact (Prog.admit_iff valid _ _ _ _).mpr
    ⟨same.trans r.exactRun, Evaluate.Mode.paid_more r.paid (Nat.le_add_right ..)⟩

/-- Keep the actual returned owner. A right tag alone promises neither rollback
nor any particular relationship to a refused reservation. -/
inductive Outcome where
  | staging (why : Prog.Denied)
  | denied (why : Evaluate.Deficit)
  | limit (why : String)
  | returned (tag : Tag) (owner : Buffer) (start call : Usage) (refused : Nat)
      (next : Option Nat)

def run (p : Procedure) (xs : List Word) (ws : List Word) (budget : Budget) (resume : Option Nat := none) :
    Except String Outcome := do
  let x ← pack p.params xs ws (resume.getD 0)
  let read ← unpack p.body.ys
  let n := xs.length
  let start := prior n resume
  if short : ¬start.Fits budget then
    return .staging (Evaluate.Deficit.missing start budget short)
  let b := start.remaining budget
  match Evaluate.evaluate (.call p.body.code.code) x.val b.cells (.budget b.steps b.frames)
      Evaluate.allowance with
  | .error (.limit msg) => return .limit msg
  | .error (.denied d _) => return .denied d
  | .ok r =>
    let (tag,⟨y,_⟩) := read r.out.1
    return .returned tag y start r.out.2 (r.log.countP (!·.clear))
      ((jump r.log).map (budget.cells + ·))

private def peaks (u : Usage) := s!"{u.steps.peak},{u.cells.peak},{u.frames.peak}"

private def describe (p : Procedure) (n : Nat) : Outcome → String
  | .staging d => s!"denied staging {CLI.explain d}"
  | .limit msg => msg
  | .denied (.gate d) => s!"denied call {CLI.explain d}"
  | .denied (.word n) => s!"denied call insufficient steps ({n} left)"
  | .denied (.cells ..) => "denied call insufficient cells"
  | .returned tag y start call refused cut =>
    let name := match tag with | .array => "array" | .left => "left" | .right => "right"
    let u := start.seq call
    let next := cut.elim "-" toString
    let linked := if p.body.code.weight > Static.linkedWeightLimit then "-" else peaks (p.quote n)
    s!"{name} data={CLI.words y} cap={y.cap} stage={peaks start} call={peaks call}" ++
      s!" total={peaks u} work={u.steps.net} live={u.cells.net} refused={refused} next={next}" ++
      s!" linked={linked} public={peaks (p.bill.demand n)}"

def request (root : Modules.Project) (args : List String) : Except String String := do
  let (resume, args) ← match args with
    | "--resume" :: s :: rest => (CLI.natural "spare capacity" s).map fun n => (some n, rest)
    | _ => pure (none, args)
  let fn::csv::steps::cells::frames::ws := args
    | throw "expected PROC CSV STEPS TOTAL_CELLS FRAMES [WORD ...]"
  let some p := root.procs.find? (·.key == fn) | throw s!"unknown exported procedure '{fn}'"
  let xs := (← CLI.parseArray csv).data
  let result ← run p xs (← ws.mapM CLI.parseWord)
    ⟨← CLI.natural "steps" steps, ← CLI.natural "cells" cells, ← CLI.natural "frames" frames⟩ resume
  return describe p xs.length result

end Owner

def main (args : List String) : IO Unit := do
  let path::rest := args | throw (IO.userError "expected a library")
  let files ← IO.ofExcept (← Lorenz.Modules.graph path)
  match Lorenz.Modules.elaborate files with
  | .error e => throw (IO.userError e)
  | .ok root =>
    unless root.tail.isEmpty do throw (IO.userError "expected a library")
    if !rest.isEmpty then IO.println (← IO.ofExcept (Owner.request root rest))
    else
      let stdin ← IO.getStdin
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        match Owner.request root (line.trimAscii.toString.splitOn " ") with
        | .error e => IO.println s!"invalid {e}"
        | .ok out => IO.println out
