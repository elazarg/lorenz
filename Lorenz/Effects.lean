import Lorenz.Accounts

/-!
# Which payments can cross a procedure boundary?

A payment needs an owner of its own kind. At a replaceable call use the
input types alone. A balance of a different name cannot pay this fee,
even when the analysis of the returned values loses all precision.
-/
namespace Lorenz.Static
open Store Ledger

def Kind.carries (tag : String) : Kind → Bool
  | .quota t => t == tag
  | .pair a b | .sum a b => a.carries tag || b.carries tag
  | .sealed _ k => k.carries tag
  | _ => false

theorem Kind.units_zero (k : Kind) {tag : String} (no : k.carries tag = false)
    (x : k.denote) : k.measure.units x tag = 0 := by
  induction k with
  | quota t => simp [carries] at no; simp [Kind.measure,quotaSize,no]
  | pair a b ha hb =>
    simp [carries] at no
    exact Nat.add_eq_zero_iff.mpr ⟨ha no.1 _, hb no.2 _⟩
  | sum a b ha hb =>
    simp [carries] at no
    cases x
    · exact ha no.1 _
    · exact hb no.2 _
  | sealed _ k h => exact h no x
  | _ => rfl

/-- Only the predicate survives erasure. The certificate quantifies over
the entire linker, including replacements selected after compilation. -/
structure Effects {α β : Type} (link : Providers → Prog Op α β) where
  maySpend : String → Bool
  quiet : ∀ tag, maySpend tag = false → ∀ env a s,
    total spend tag ((link env).history sem observe a s) = 0

namespace Effects
variable {α β γ : Type}

def seq {p : Providers → Prog Op α β} {q : Providers → Prog Op β γ}
    (x : Effects p) (y : Effects q) : Effects (fun e => (p e).seq (q e)) where
  maySpend t := x.maySpend t || y.maySpend t
  quiet t no e a s := by
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp no
    rw [Prog.history, Ledger.append, x.quiet t l, y.quiet t r, Nat.zero_add]

def first {p : Providers → Prog Op α β} (x : Effects p) :
    Effects (fun e => Prog.first (γ := γ) (p e)) :=
  ⟨x.maySpend, fun t no e a s => x.quiet t no e a.1 s⟩

def branch {p : Providers → Prog Op α γ} {q : Providers → Prog Op β γ}
    (x : Effects p) (y : Effects q) : Effects (fun e => (p e).branch (q e)) where
  maySpend t := x.maySpend t || y.maySpend t
  quiet t no e a s := by
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp no
    cases a with
    | inl a => exact x.quiet t l e a s
    | inr b => exact y.quiet t r e b s

def loop {p : Providers → Prog Op α α} (x : Effects p) (n : Nat) :
    Effects (fun e => Prog.loop n (p e)) where
  maySpend t := n != 0 && x.maySpend t
  quiet t no e a s := by
    rw [Prog.history]
    cases n with
    | zero => rfl
    | succ n =>
      have h : x.maySpend t = false := by simpa using no
      clear no
      generalize n+1 = count
      induction count generalizing a s with
      | zero => rfl
      | succ k ih =>
        rw [Prog.historyLoop, Ledger.append, x.quiet t h, ih, Nat.zero_add]

def call {p : Providers → Prog Op α β} (x : Effects p) :
    Effects (fun e => (p e).call) :=
  ⟨x.maySpend, fun t no e a s => x.quiet t no e a s⟩

private def primitive (op : Op α β) : Effects (fun _ => Prog.prim op) where
  maySpend t := match op with
    | .spend k => k == t
    | _ => false
  quiet t no _ a s := by
    cases op
    case spend => simp at no; simp [Prog.history,observe,units,no]
    case request | reserve | splitQuota =>
      simp only [Prog.history, observe, sem, Buffer.reserve]
      split <;> (try split) <;> simp [units,spend]
    all_goals simp [Prog.history,observe,units,spend]

def closed {α β : Type} : (p : Prog Op α β) → Effects (fun _ => p)
  | .prim op => primitive op
  | .seq a b => (closed a).seq (closed b)
  | .first a => (closed a).first
  | .branch a b => (closed a).branch (closed b)
  | .loop n a => (closed a).loop n
  | .call a => (closed a).call
  | .tick _ | .skip | .unit | .ununit | .inl | .inr | .swap | .dist | .assoc =>
    ⟨fun _ => false, fun _ _ _ _ _ => rfl⟩

def invoke {b : Named.Signature} (select : Providers → b.Implementation) :
    Effects (fun e => (select e).code) where
  maySpend t := (Named.layout b.params).carries t
  quiet t no e a s := by
    have bound := (select e).spend_le a s t
    rw [Kind.units_zero _ no] at bound
    exact Nat.eq_zero_of_le_zero bound

end Effects
end Lorenz.Static
