import Lorenz.Evaluate
import Lorenz.Require

/-!
# Certified execution of the cell sweep

Collect each path once, share a stable prefix and thread the remaining
checker allowance across probes. Proofs erase to the rows and endpoint
used by the CLI. The reference definitions remain unchanged.
-/
namespace Lorenz.Evaluate
open Store Verify

def changes := 4096

variable {p : Program} {s : Nat}

def fits (r : Receipt p () s) (b : Budget) : Except Prog.Denied Unit :=
  if h : r.out.2.Fits b then .ok () else .error (Deficit.missing r.out.2 b h)

theorem fits_sound (r : Receipt p () s) (steps frames : Nat)
    (h : fits r ⟨steps,s,frames⟩ = .ok ()) :
    p.admit sem () ⟨steps,s,frames⟩ = some r.out := by
  refine (Prog.admit_iff valid _ _ _ _).mpr ⟨r.exactRun,?_⟩
  unfold fits at h
  split at h
  · assumption
  · contradiction

private theorem paid (g : Goal) (r : Funded p () s (.budget g.steps g.frames)) :
    probe p g s =
      if g.accepts (r.log.filterMap g.observation.channel.buffer?) (Ledger.report r.log) then .ok (jump r.log)
      else .error (.mismatch s (r.log.filterMap g.observation.channel.buffer?) (Ledger.report r.log)) := by
  have yes := r.admitted
  change p.admit sem () (g.budget s) = some r.out at yes
  unfold Prog.admit at yes
  unfold probe
  cases eq : p.attempt sem () (g.budget s) with
  | error e => simp [eq,Except.toOption] at yes
  | ok out => simp only [events_eq,r.exactLog]

private def asRow (r : Receipt p () s) : Profile.Row :=
  ⟨s,jump r.log,r.out.2,(r.log.filterMap Event.buffer?).map Buffer.data,
    (r.log.filterMap Channel.published.buffer?).map Buffer.data, Ledger.report r.log⟩

private theorem asRow_eq (r : Receipt p () s) : Profile.row p s = asRow r := by
  simp only [Profile.row,Prog.trace_eq,asRow,r.exactRun,r.exactLog]

abbrev Retry (p : Program) (s : Nat) :=
  (t : Nat) → s ≤ t → Nat → Except String (Receipt p () t)

private def later {t : Nat} (again : Retry p s) (le : s ≤ t) : Retry p t :=
  fun n h => again n (Nat.le_trans le h)

private def moreRows {s : Nat} (r : Receipt p () s) (again : Retry p s) (gas : Nat) :
    Except String {rs : List Profile.Row // Profile.table p s gas = some rs} := do
  let item := asRow r
  match eq : item.gap with
  | none =>
    return ⟨[item],by rw [Profile.table,asRow_eq r]; simp [← show item = asRow r from rfl,eq]⟩
  | some gap =>
    match gasEq : gas with
    | 0 => throw s!"inconclusive after {changes} reservation changes"
    | n+1 =>
      let le := Nat.le_add_right s gap
      let next ← again (s+gap) le r.left
      let rest ← moreRows next (later again le) n
      return ⟨item :: rest.val,by
        rw [Profile.table,asRow_eq r]
        simp [← show item = asRow r from rfl,eq,gasEq,rest.property]⟩

def table (p : Program) (start : Nat) :
    Except String {rs : List Profile.Row // Profile.table p start changes = some rs} := do
  let plan ← prepare p () start none allowance
  moreRows plan.first plan.again changes

/-- The deficit is local. Adding the shortfall to the entry balance gives
the cost through this gate on this prefix. Changing the initial pool can
also change the prefix, so this is not a recommendation for the next run. -/
private def shortfall (kind : String) (need available entry : Nat) : String :=
  let describe (n k : Nat) :=
    let unit := if n == 1 then kind else kind ++ "s"
    s!"need {n} {unit}, only {k} available"
  let gate := s!"{describe need available} at the first unfunded gate"
  if available == entry then gate
  else gate ++ s!" (on this prefix, {describe (entry + (need - available)) entry})"

private def Deficit.message (s : Nat) (m : Mode) : Deficit → String
  | .word n => s!"word evaluation exceeds {n} available steps"
  | .cells need avail => shortfall "cell" need avail s
  | .gate why =>
    let n := why.need
    let b := why.available
    if b.steps < n.steps then shortfall "step" n.steps b.steps (m.draw.getD b.steps)
    else if b.cells < n.cells then shortfall "cell" n.cells b.cells s
    else
      let frames := match m with | .budget _ k => k | _ => b.frames
      shortfall "frame" n.frames b.frames frames

def Fault.message {p : Code α β} {a : α} {m : Mode} : Fault p a s m → String
  | .limit msg => msg
  | .denied d _ => d.message s m

def runBudget (p : Program) (b : Budget) :
    Except String (Funded p () b.cells (.budget b.steps b.frames)) :=
  (evaluate p () b.cells (.budget b.steps b.frames) allowance).mapError Fault.message

def funding (p : Program) (s : Nat) : Except String (Funded p () s .funding) :=
  (evaluate p () s .funding allowance).mapError Fault.message

/-- A failed sweep agrees with the reference failure at the first bad pool.
Only checker limits carry no claim about the selected program. -/
inductive Stopped (p : Program) (g : Goal) (s gas : Nat) where
  | limit (cells : Nat) (msg : String)
  | denied (cells : Nat) (d : Deficit)
      (proof : ∃ why, sweep p g s gas = .error (.denied cells why) ∧ d.Describes why)
  | failed (why : Failure) (proof : sweep p g s gas = .error why)

variable {g : Goal} {gas : Nat}

private def Stopped.probe : Fault p () s (.budget g.steps g.frames) → Stopped p g s gas
  | .limit msg => .limit s msg
  | .denied d bad => .denied s d (by
      obtain ⟨why,err,desc⟩ := bad
      change p.attempt sem () (g.budget s) = .error why at err
      exact ⟨why,by rw [sweep,Verify.probe,err],desc⟩)

private def Stopped.earlier {t n : Nat} (eq : sweep p g s gas = sweep p g t n) :
    Stopped p g t n → Stopped p g s gas
  | .limit cells msg => .limit cells msg
  | .denied cells d bad => .denied cells d (by rwa [eq])
  | .failed why bad => .failed why (eq.trans bad)

private def visit {s : Nat} (g : Goal) (r : Funded p () s (.budget g.steps g.frames))
    (again : (t : Nat) → s ≤ t → Nat → Result p () t (.budget g.steps g.frames)) (gas : Nat) :
    Except (Stopped p g s gas) {last : Nat // sweep p g s gas = .ok last} := do
  let bs := r.log.filterMap g.observation.channel.buffer?
  let spent := Ledger.report r.log
  if ok : g.accepts bs spent = true then
    have proof : probe p g s = .ok (jump r.log) := by rw [paid g r,ite_eq_left ok]
    match eq : jump r.log with
    | none =>
      return ⟨s,by rw [sweep,proof,eq]⟩
    | some gap =>
      match gasEq : gas with
      | 0 => throw (.failed (.unknown s) (by rw [gasEq,sweep,proof,eq]))
      | n+1 =>
        let le := Nat.le_add_right s gap
        have same : sweep p g s gas = sweep p g (s+gap) n := by rw [gasEq,sweep,proof,eq]
        let next ← (again (s+gap) le r.left).mapError (fun bad => .earlier same (.probe bad))
        let rest ← (visit g next (fun t h => again t (Nat.le_trans le h)) n).mapError (.earlier same)
        return ⟨rest.val,same.trans rest.property⟩
  else throw (.failed (.mismatch s bs spent) (by rw [sweep,paid g r,ite_eq_right ok]))

def verifyChecked (p : Program) (g : Goal) (start : Nat) :
    Except (Stopped p g start changes) {last : Nat // sweep p g start changes = .ok last} := do
  let plan ← (schedule p () start (.budget g.steps g.frames) allowance).mapError Stopped.probe
  visit g plan.first plan.again changes

abbrev Stop := Sum String Failure

private def atCells (n : Nat) (msg : String) : Stop :=
  .inl s!"at {n} {if n == 1 then "cell" else "cells"}, {msg}"

def verify (p : Program) (g : Goal) (start : Nat) :
    Except Stop {last : Nat // sweep p g start changes = .ok last} :=
  (verifyChecked p g start).mapError fun
    | .limit n msg => atCells n msg
    | .denied n d _ => atCells n (d.message n (.budget g.steps g.frames))
    | .failed why _ => .inr why

end Lorenz.Evaluate
