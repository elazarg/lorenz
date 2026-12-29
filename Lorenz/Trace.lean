import Lorenz.Admission
import Lorenz.Store

/-!
# Observing a run

An observer sees one primitive's input, free-cell allowance and receipt.
It can record a single event or remain silent. The specification lists
events in execution order. The executable threads an accumulator through
the chosen path, evaluates each primitive once and reverses the log once.
Tracing is for replay after admission and has no effect on Lorenz charges.
-/

namespace Lorenz

abbrev Observer (Op : Type → Type → Type) (E : Type u) :=
  ∀ {α β : Type}, Op α β → α → Nat → β × Usage → Option E

/-- A proof can expose every primitive input without extending the
observable source language. All ordinary histories then share one order. -/
structure Occurrence (Op : Type → Type → Type) where
  A : Type
  B : Type
  op : Op A B
  input : A
  free : Nat

def Occurrence.all {Op} : Observer Op (Occurrence Op) :=
  fun op a s _ => some ⟨_,_,op,a,s⟩

def Occurrence.see {Op} {E : Type u} (sem : Sem Op) (w : Observer Op E)
    (x : Occurrence Op) : Option E := w x.op x.input x.free (sem x.op x.input x.free)

namespace Prog

variable {Op : Type → Type → Type} {E : Type u} {α β γ : Type}

def historyLoop (step : α → Nat → α × Usage) (record : α → Nat → List E) :
    Nat → α → Nat → List E
  | 0, _, _ => []
  | n+1, a, s =>
    let r := step a s
    record a s ++ historyLoop step record n r.1 (r.2.cells.remaining s)

/-- In a sequence the suffix sees the exact output and remaining storage
of the prefix. Only the chosen arm contributes events. -/
def history (sem : Sem Op) (watch : Observer Op E) {α β : Type} :
    Prog Op α β → α → Nat → List E
  | .skip, _, _ | .tick _, _, _ | .swap, _, _ | .unit, _, _ | .ununit, _, _
  | .dist, _, _ | .assoc, _, _ | .inl, _, _ | .inr, _, _ => []
  | .prim op, a, s => (watch op a s (sem op a s)).toList
  | .seq x y, a, s =>
    let r := x.run sem a s
    x.history sem watch a s ++ y.history sem watch r.1 (r.2.cells.remaining s)
  | .first x, (a,_), s => x.history sem watch a s
  | .branch x y, choice, s =>
    choice.elim (fun a => x.history sem watch a s) (fun b => y.history sem watch b s)
  | .loop n body, a, s => historyLoop (body.run sem) (body.history sem watch) n a s
  | .call body, a, s => body.history sem watch a s

/-- Recover any partial observation, including observations that hide
some of the steps seen by another observer. -/
theorem history_project (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β)
    (a : α) (s : Nat) :
    (p.history sem Occurrence.all a s).filterMap (Occurrence.see sem watch) =
      p.history sem watch a s := by
  induction p generalizing s with
  | prim op =>
    simp only [history,Occurrence.all,Option.toList_some,List.filterMap_cons,
      List.filterMap_nil,Occurrence.see]
    cases watch op a s (sem op a s) <;> rfl
  | seq p q ih ik => simp only [history,List.filterMap_append,ih,ik]
  | first _ ih => exact ih _ _
  | branch _ _ ih ik => cases a with
    | inl x => exact ih x s
    | inr y => exact ik y s
  | loop n p ih =>
    simp only [history]
    induction n generalizing a s with
    | zero => rfl
    | succ n rest => simp only [historyLoop,List.filterMap_append,ih,rest]
  | call _ ih => exact ih _ _
  | _ => rfl

private abbrev Log (α : Type) (E : Type u) := (α × Usage) × List E

private def nextLog (x : Log β E) (k : β → Nat → List E → Log γ E) (s : Nat) : Log γ E :=
  let t := k x.1.1 (x.1.2.cells.remaining s) x.2
  ((t.1.1, x.1.2.seq t.1.2), t.2)

private def loopLog (step : α → Nat → List E → Log α E) : Nat → α → Nat → List E → Log α E
  | 0, a, _, acc => ((a, .zero), acc)
  | n+1, a, s, acc => nextLog (step a s acc) (loopLog step n) s

private def record (sem : Sem Op) (watch : Observer Op E) {α β : Type} :
    Prog Op α β → α → Nat → List E → Log β E
  | .prim op, a, s, acc =>
    let r := sem op a s
    (r, match watch op a s r with | some e => e :: acc | none => acc)
  | .seq x y, a, s, acc => nextLog (record sem watch x a s acc) (record sem watch y) s
  | .first x, (a,c), s, acc =>
    let t := record sem watch x a s acc
    (((t.1.1, c), t.1.2), t.2)
  | .branch x y, choice, s, acc =>
    choice.elim (fun a => record sem watch x a s acc) (fun b => record sem watch y b s acc)
  | .loop n body, a, s, acc => loopLog (record sem watch body) n a s acc
  | .call body, a, s, acc =>
    let t := record sem watch body a s acc
    ((t.1.1, t.1.2.invoke), t.2)
  | p, a, s, acc => (p.run sem a s, acc)

private theorem record_eq (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β)
    (a : α) (s : Nat) (acc : List E) :
    record sem watch p a s acc = (p.run sem a s, (p.history sem watch a s).reverse ++ acc) := by
  induction p generalizing s acc with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => rfl
  | prim op =>
    simp only [record, history, run]
    cases watch op a s (sem op a s) <;> rfl
  | seq x y ih ik =>
    simp only [record, history, run, ih, ik, nextLog, thenRun, List.reverse_append, List.append_assoc]
  | first x ih =>
    obtain ⟨a, c⟩ := a
    simp only [record, history, run, ih]
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a s acc
    | inr b => exact ik b s acc
  | loop n body ih =>
    rw [record, run, history]
    induction n generalizing a s acc with
    | zero => rfl
    | succ n hk =>
      simp only [loopLog, historyLoop, iter, nextLog, thenRun, ih, hk,
        List.reverse_append, List.append_assoc]
  | call body ih => simp only [record, history, run, ih]

def trace (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β) (a : α) (s : Nat) :
    (β × Usage) × List E :=
  let t := record sem watch p a s []
  (t.1, t.2.reverse)

theorem trace_eq (sem : Sem Op) (watch : Observer Op E) (p : Prog Op α β) (a : α) (s : Nat) :
    p.trace sem watch a s = (p.run sem a s, p.history sem watch a s) := by
  simp [trace, record_eq]

theorem trace_admitted {sem : Sem Op} (h : Valid sem) (watch : Observer Op E)
    (p : Prog Op α β) (a : α) (b : Budget) {out : β × Usage}
    (ok : p.admit sem a b = some out) :
    p.trace sem watch a b.cells = (out, p.history sem watch a b.cells) := by
  rw [trace_eq, ((admit_iff h _ _ _ _).mp ok).1]

end Prog

namespace Store

/-- Local decisions about owned units have no storage threshold. Only
buffer refusals constrain how far the storage sweep may advance. -/
inductive Movement where
  | grant (amount : Nat)
  | split (amount : Nat)
  | short (requested missing : Nat)
  | merge (amount : Nat)
  | spend (amount : Nat)
  | settle (amount : Nat)
  deriving Repr, DecidableEq

inductive Event where
  | quota (tag : String) (movement : Movement)
  | drop (b : Buffer)
  | publish (b : Buffer)
  | ready (width : Nat)
  /-- Extra cells needed to turn this refusal into a successful reservation
  for this input while holding all earlier choices fixed. -/
  | refused (width shortfall : Nat)
  deriving Repr, DecidableEq

def observe : Observer Op Event
  | _, _, .drop, b, _, _ => some (.drop b)
  | _, _, .publish, b, _, _ => some (.publish b)
  | _, _, .grant tag n, _, _, _ => some (.quota tag (.grant n))
  | _, _, .settle tag, q, _, _ => some (.quota tag (.settle q.balance))
  | _, _, .spend tag, q, _, _ => some (.quota tag (.spend q.balance))
  | _, _, .mergeQuota tag, (_,part), _, _ => some (.quota tag (.merge part.balance))
  | _, _, .splitQuota tag, (q,w), _, _ =>
    some (.quota tag (if w.toNat ≤ q.balance then .split w.toNat
      else .short w.toNat (w.toNat - q.balance)))
  | _, _, .request limit, (b,x), s, r =>
    let width := min x.toNat limit
    some (r.1.elim (fun _ => .ready width) (fun _ => .refused width (b.required width - s)))
  | _, _, .reserve width, b, s, r =>
    some (r.1.elim (fun _ => .ready width) (fun _ => .refused width (b.required width - s)))
  | _, _, _, _, _, _ => none

def events (p : Prog Op Unit Unit) (cells : Nat) : List Event :=
  (p.trace sem observe () cells).2

/-- Audit observes every buffer release. Only the pool may mark a release
as a public result. Both projections read the same ordered trace. -/
inductive Channel where
  | audit
  | published
  deriving Repr, DecidableEq

def Channel.buffer? : Channel → Event → Option Buffer
  | _, .publish b | .audit, .drop b => some b
  | _, _ => none

abbrev Event.buffer? := Channel.audit.buffer?

def observations (ch : Channel) (p : Prog Op Unit Unit) (cells : Nat) : List Buffer :=
  (events p cells).filterMap ch.buffer?

abbrev drops := observations .audit

abbrev publications := observations .published

theorem events_eq (p : Prog Op Unit Unit) (cells : Nat) :
    events p cells = p.history sem observe () cells := by rw [events, Prog.trace_eq]

theorem observations_eq (ch : Channel) (p : Prog Op Unit Unit) (cells : Nat) :
    observations ch p cells = (p.history sem observe () cells).filterMap ch.buffer? := by
  rw [observations,events_eq]

theorem drops_eq (p : Prog Op Unit Unit) (cells : Nat) :
    drops p cells = (p.history sem observe () cells).filterMap Event.buffer? := by
  exact observations_eq .audit p cells

end Store
end Lorenz
