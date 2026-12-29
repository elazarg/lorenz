import Lorenz.Frame
import Lorenz.Conservation
import Lorenz.Accounts

/-!
# A cut just before an executed primitive

Count occurrences using any observer. A cut at that index splits every
other history at the same operation, even when one of the observers is
silent there. It records the input, free cells and resources held aside
by enclosing frames. The prefix is enough to recover every quota balance.
This construction is for proofs and does not add events to the program.
-/

namespace Lorenz.Static
open Store Ledger

variable {α β γ : Type} {E : Type u} {i : Account α} {j : Account β}

/-- Enough free space makes the subtraction in `remaining` exact. -/
theorem Shape.total_cells {p : Prog Op α β} (h : Shape i j p) (a : α) (s : Nat)
    (paid : (p.run sem a s).2.cells.peak ≤ s) :
    let r := p.run sem a s
    j.cells r.1 + r.2.cells.remaining s = i.cells a + s := by
  have usage := (h.balanced a s).1
  have balance := Demand.balance (Prog.run_valid Store.valid p a s).2.1 paid
  dsimp only
  omega

abbrev History := List (Occurrence Op)

structure Cut extends Occurrence Op where
  frame : Account.Totals
  prior : History
  later : History

namespace Cut

def event (c : Cut) (watch : Observer Op E) := c.toOccurrence.see sem watch

def before (c : Cut) (watch : Observer Op E) : List E :=
  c.prior.filterMap (Occurrence.see sem watch)

def after (c : Cut) (watch : Observer Op E) : List E :=
  c.later.filterMap (Occurrence.see sem watch)

def owned (c : Cut) : Account.Totals := (inputSize c.op).totals c.input

/-- On an unpaid reference path, quota replay and all history equations
still hold. Exact free space additionally needs the storage peak to fit. -/
structure Valid (c : Cut) (start : Account.Totals) (s : Nat) (cost : Demand)
    (allowed : Bool) (trace : History) : Prop where
  split : trace = c.prior ++ c.toOccurrence :: c.later
  accounts : ∀ tag, Accounts tag (start.units tag)
    (c.owned.units tag + c.frame.units tag) (c.before observe) allowed
  cells : cost.peak ≤ s → (sem c.op c.input c.free).2.cells.peak ≤ c.free ∧
    c.owned.cells + c.frame.cells + c.free = start.cells + s

private def Locate (watch : Observer Op E) (start : Account.Totals) (s : Nat)
    (cost : Demand) (allowed : Bool) (trace : History) : Prop :=
  ∀ n e, (trace.filterMap (Occurrence.see sem watch))[n]? = some e → ∃ c : Cut,
    c.Valid start s cost allowed trace ∧ (c.before watch).length = n ∧ c.event watch = some e

variable {watch : Observer Op E} {start : Account.Totals} {s : Nat}
  {cost : Demand} {allowed other : Bool} {trace : History}

/-- All observers use the same prefix of primitive occurrences. -/
theorem Valid.history {p : Prog Op α β} {a : α} {n : Nat} {c : Cut}
    (ok : c.Valid start s cost allowed (p.history sem Occurrence.all a n))
    (w : Observer Op E) :
    p.history sem w a n = c.before w ++ (c.event w).toList ++ c.after w := by
  rw [← Prog.history_project sem w,ok.split,List.filterMap_append,List.filterMap_cons]
  simp only [before,after,event,List.append_assoc]
  cases c.toOccurrence.see sem w <;> rfl

/-- The prefix belonging to the selected index can be recovered from
the corresponding public history, even when events repeat. -/
theorem Valid.take {p : Prog Op α β} {a : α} {n r : Nat} {c : Cut}
    (ok : c.Valid start s cost allowed (p.history sem Occurrence.all a r))
    (w : Observer Op E) (idx : (c.before w).length = n) :
    (p.history sem w a r).take n = c.before w := by
  rw [ok.history w,← idx,List.append_assoc,List.take_left]

/-- At entry to a primitive, subtract payments and settlements already
made. A later grant cannot increase this bound. A caller's other owners
are unavailable to the primitive. -/
theorem Valid.balance {c : Cut} (ok : c.Valid start s cost allowed trace) (tag : String) :
    start.units tag + total grant tag (c.before observe) =
      c.owned.units tag + c.frame.units tag + total spend tag (c.before observe) +
        total returned tag (c.before observe) :=
  (ok.accounts tag).balance

theorem Valid.units_le {p : Prog Op α β} {a : α} {n : Nat} {c : Cut}
    (ok : c.Valid start s cost allowed (p.history sem Occurrence.all a n)) (tag : String) :
    c.owned.units tag ≤ start.units tag + total grant tag (p.history sem observe a n) := by
  have eq := ok.balance tag
  rw [ok.history observe,Ledger.append,Ledger.append]
  omega

private theorem Locate.weaken (h : Locate watch start s cost allowed trace)
    (f : other = true → allowed = true) : Locate watch start s cost other trace := by
  intro n e hit
  obtain ⟨c,hc,atN,seen⟩ := h n e hit
  exact ⟨c,⟨hc.split,fun t => (hc.accounts t).weaken f,hc.cells⟩,atN,seen⟩

private theorem Locate.frame (h : Locate watch start s cost allowed trace)
    (extra : Account.Totals) : Locate watch (start.add extra) s cost allowed trace := by
  intro n e hit
  obtain ⟨c,hc,atN,seen⟩ := h n e hit
  refine ⟨{c with frame := c.frame.add extra},⟨hc.split,?_,?_⟩,atN,seen⟩
  · intro tag
    simp only [Account.Totals.add, ← Nat.add_assoc]
    exact (hc.accounts tag).frame _
  · intro paid
    obtain ⟨funded,balance⟩ := hc.cells paid
    refine ⟨funded,?_⟩
    simp only [Account.Totals.add,owned] at balance ⊢
    omega

private theorem Locate.seq {p : Prog Op α β} (q : Prog Op β γ) (hp : Shape i j p)
    (a : α) (s : Nat)
    (left : Locate watch (i.totals a) s (p.run sem a s).2.cells (p.allowed .pool)
      (p.history sem Occurrence.all a s))
    (right : ∀ x t, Locate watch (j.totals x) t (q.run sem x t).2.cells (q.allowed .pool)
      (q.history sem Occurrence.all x t)) :
    Locate watch (i.totals a) s ((p.seq q).run sem a s).2.cells ((p.seq q).allowed .pool)
      ((p.seq q).history sem Occurrence.all a s) := by
  let r := p.run sem a s
  let t := r.2.cells.remaining s
  have funded := Demand.seq_fits (Prog.run_valid Store.valid p a s).2.1
    (q.run sem r.1 t).2.cells s
  intro n e hit
  rw [Prog.history_project,Prog.history] at hit
  by_cases earlier : n < (p.history sem watch a s).length
  · rw [List.getElem?_append_left earlier] at hit
    obtain ⟨c,hc,atN,seen⟩ := left n e (by rwa [Prog.history_project])
    refine ⟨{c with later := c.later ++ q.history sem Occurrence.all r.1 t},
      ⟨?_,fun tag => (hc.accounts tag).weaken (fun ok => (Bool.and_eq_true_iff.mp ok).1),
        fun paid => hc.cells (funded.mp paid).1⟩,atN,seen⟩
    simp only [Prog.history,hc.split,List.append_assoc,List.cons_append,r,t]
  · have le := Nat.le_of_not_gt earlier
    rw [List.getElem?_append_right le] at hit
    obtain ⟨c,hc,atN,seen⟩ := right r.1 t (n - (p.history sem watch a s).length) e
      (by rw [Prog.history_project]; exact hit)
    refine ⟨{c with prior := p.history sem Occurrence.all a s ++ c.prior},
      ⟨?_,?_,?_⟩,?_,seen⟩
    · simp only [Prog.history,hc.split,List.append_assoc,t,r]
    · intro tag
      simp only [before,List.filterMap_append,Prog.history_project]
      exact (hp.accounts a s tag).seq (hc.accounts tag)
    · intro paid
      obtain ⟨first,rest⟩ := funded.mp paid
      obtain ⟨step,eq⟩ := hc.cells rest
      exact ⟨step,eq.trans (hp.total_cells a s first)⟩
    · simp only [before,List.filterMap_append,Prog.history_project,List.length_append] at atN ⊢
      omega

private theorem Locate.none (h : trace = []) :
    Locate watch start s cost allowed trace := by
  intro n e hit
  simp [h] at hit

private theorem Locate.prim (op : Op α β) (a : α) (s : Nat) :
    Locate watch ((inputSize op).totals a) s (sem op a s).2.cells
      ((Prog.prim op).allowed .pool) ((Prog.prim op).history sem Occurrence.all a s) := by
  intro n e hit
  rw [Prog.history_project,Prog.history] at hit
  cases out : watch op a s (sem op a s) with
  | none => simp [out] at hit
  | some x =>
    cases n with
    | succ n => simp [out] at hit
    | zero =>
      have eq : x = e := by simpa [out] using hit
      subst x
      exact ⟨⟨⟨α,β,op,a,s⟩,unitSize.totals (),[],[]⟩,
        ⟨rfl,fun _ => .nil _ _,fun paid => ⟨paid,rfl⟩⟩,rfl,out⟩

end Cut

/-- The nth event is produced by a primitive in a common execution
context. The context can be read with any observer. -/
theorem Shape.cutAt {p : Prog Op α β} (h : Shape i j p) (a : α) (s : Nat)
    (watch : Observer Op E) {n : Nat} {e : E} (hit : (p.history sem watch a s)[n]? = some e) :
    ∃ c : Cut, c.Valid (i.totals a) s (p.run sem a s).2.cells (p.allowed .pool)
      (p.history sem Occurrence.all a s) ∧ (c.before watch).length = n ∧ c.event watch = some e := by
  suffices Cut.Locate watch (i.totals a) s (p.run sem a s).2.cells (p.allowed .pool)
      (p.history sem Occurrence.all a s) from this n e (by rwa [Prog.history_project])
  clear hit
  induction h generalizing s with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => exact Cut.Locate.none rfl
  | prim op => exact Cut.Locate.prim op a s
  | seq hp _ ih ik => exact Cut.Locate.seq _ hp a s (ih a s) ik
  | @first _ _ _ _ _ _ k _ ih => exact (ih a.1 s).frame (k.totals a.2)
  | branch _ _ ih ik =>
    cases a with
    | inl x => exact (ih x s).weaken fun ok => (Bool.and_eq_true_iff.mp ok).1
    | inr y => exact (ik y s).weaken fun ok => (Bool.and_eq_true_iff.mp ok).2
  | @loop _ body m _ hb ih =>
    induction m generalizing a s with
    | zero => exact Cut.Locate.none rfl
    | succ m rest =>
      exact (Cut.Locate.seq (.loop m body) hb a s (ih a s) rest).weaken
        fun ok => Bool.and_eq_true_iff.mpr ⟨ok,ok⟩
  | call _ ih => exact ih a s

theorem Shape.cut {p : Prog Op α β} (h : Shape i j p) (a : α) (s : Nat)
    (watch : Observer Op E) {e : E} (seen : e ∈ p.history sem watch a s) :
    ∃ c : Cut, c.Valid (i.totals a) s (p.run sem a s).2.cells (p.allowed .pool)
      (p.history sem Occurrence.all a s) ∧ c.event watch = some e := by
  obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨c,ok,_,evidence⟩ := h.cutAt a s watch hit
  exact ⟨c,ok,evidence⟩

end Lorenz.Static
