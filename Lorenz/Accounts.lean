import Lorenz.Interface
import Lorenz.QuotaDemand

/-!
# Conservation by resource name

A procedure's only authority to spend comes from its arguments. Each
prefix receives the balance left by the preceding one. The proof uses
the same history as metered execution, including nested calls. No
assumption about the initial free cells or the provider's postconditions
is required.
-/
namespace Lorenz.Store

namespace Quota

variable {tag : String} {q rest part old : Quota tag} {n : Nat}

theorem split_iff : q.split n = .inl (rest,part) ↔
    n ≤ q.balance ∧ rest.balance = q.balance - n ∧ part.balance = n := by
  cases rest
  cases part
  unfold split
  split <;> simp_all [eq_comm] <;> omega

theorem refused_iff : q.split n = .inr old ↔ q.balance < n ∧ old = q := by
  unfold split
  split <;> simp_all [eq_comm] <;> omega

theorem restore (ok : q.split n = .inl (rest,part)) : rest.merge part = q := by
  obtain ⟨h,hr,hp⟩ := split_iff.mp ok
  simp only [merge,hr,hp,Nat.sub_add_cancel h]

end Quota

namespace Ledger

/-- Also useful with a nonempty input, for example a suspended job. -/
structure Accounts (tag : String) (before after : Nat) (log : List Event) (internal : Bool) : Prop where
  replay : Demand.replay (gates programGate tag log) before = some after
  localOnly : internal = true → total grant tag log = 0 ∧ total returned tag log = 0

variable {tag : String} {a b c : Nat} {xs ys : List Event} {u v : Bool}

/-- Quantitative conservation follows from replay. The converse would
miss a transient overdraft earlier in the trace. -/
theorem Accounts.balance (h : Accounts tag a b xs u) :
    a + total grant tag xs = b + total spend tag xs + total returned tag xs := by
  have net := (Demand.replay_iff.mp h.replay).2
  rw [program_net] at net
  omega

theorem Accounts.nil (n : Nat) (flag : Bool) : Accounts tag n n [] flag :=
  ⟨rfl, fun _ => ⟨rfl,rfl⟩⟩

theorem Accounts.seq (h : Accounts tag a b xs u) (k : Accounts tag b c ys v) :
    Accounts tag a c (xs ++ ys) (u && v) := by
  constructor
  · rw [gates_append]
    exact Demand.replay_seq h.replay k.replay
  · intro ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp [h.localOnly l,k.localOnly r]

theorem Accounts.weaken (h : Accounts tag a b xs u) (f : v = true → u = true) :
    Accounts tag a b xs v :=
  ⟨h.replay, fun ok => h.localOnly (f ok)⟩

theorem Accounts.frame (h : Accounts tag a b xs u) (n : Nat) :
    Accounts tag (a + n) (b + n) xs u :=
  ⟨Demand.replay_frame h.replay n,h.localOnly⟩

theorem Accounts.spent (h : Accounts tag a b xs u) (ok : u = true) :
    b + total spend tag xs = a := by
  obtain ⟨hg,hr⟩ := h.localOnly ok
  simpa only [hg,hr,Nat.add_zero] using h.balance.symm

end Ledger
end Lorenz.Store

namespace Lorenz.Static
open Store Ledger

variable {α β : Type} {i : Account α} {j : Account β}

private theorem primitive_accounts (op : Op α β) (a : α) (s : Nat) (tag : String) :
    Accounts tag ((inputSize op).units a tag) ((outputSize op).units (sem op a s).1 tag)
      ((Prog.prim op).history sem observe a s) ((Prog.prim op).allowed .pool) := by
  cases op
  case edit e =>
    have same := congrArg (fun t => t.units tag) (e.same a)
    simp only [Account.totals] at same
    change Accounts tag _ (Kind.measure _ |>.units (e.apply a) tag) [] _
    rw [same]
    exact .nil _ _
  case splitQuota t =>
    simp only [Prog.history, observe, sem, Quota.split, inputSize, outputSize,
      pair, quotaSize, wordSize, sum]
    by_cases same : t = tag <;> by_cases enough : a.2.toNat ≤ a.1.balance <;> constructor <;>
      simp [same,enough,units,grant,returned,gates,programGate,Demand.replay] <;> omega
  case mergeQuota t =>
    by_cases same : t = tag <;> constructor <;>
      simp [same,Prog.history,observe,sem,Quota.merge,inputSize,outputSize,
        pair,quotaSize,units,grant,returned,gates,programGate,Demand.replay] <;> omega
  case request | reserve =>
    simp only [Prog.history,observe,sem,Buffer.reserve]
    split <;> (try split) <;> constructor <;>
      simp [inputSize,outputSize,pair,sum,bufferSize,wordSize,pendingSize,units,gates,Demand.replay]
  case grant t n | settle t | spend t =>
    by_cases same : t = tag <;> constructor <;>
      simp [same,inputSize,outputSize,unitSize,quotaSize,Prog.history,sem,observe,
        Prog.allowed,gates,programGate,Demand.replay,units,grant,returned]
  case testLen =>
    simp only [sem]
    split <;> exact .nil _ _
  all_goals
    constructor <;> simp [inputSize,outputSize,pair,bufferSize,wordSize,pendingSize,
      unitSize,savedSize,free,sem,Prog.history,observe,units,gates,Demand.replay]

theorem Shape.accounts {p : Prog Op α β} (h : Shape i j p) (a : α) (s : Nat) (tag : String) :
    Accounts tag (i.units a tag) (j.units (p.run sem a s).1 tag)
      (p.history sem observe a s) (p.allowed .pool) := by
  induction h generalizing s with
  | skip | tick | unit | ununit | inl | inr => exact .nil _ _
  | swap =>
    simp only [Prog.run,pair,Nat.add_comm]
    exact .nil _ _
  | assoc =>
    simp only [Prog.run,pair,Nat.add_assoc]
    exact .nil _ _
  | dist =>
    obtain ⟨x,y⟩ := a
    cases x <;> exact .nil _ _
  | prim op => exact primitive_accounts op a s tag
  | seq _ _ ih ik => exact (ih _ _).seq (ik _ _)
  | first _ ih => exact (ih a.1 s).frame _
  | branch _ _ ih ik =>
    cases a with
    | inl x => exact (ih x s).weaken fun ok => (Bool.and_eq_true_iff.mp ok).1
    | inr x => exact (ik x s).weaken fun ok => (Bool.and_eq_true_iff.mp ok).2
  | @loop _ body n _ _ ih =>
    simp only [Prog.run,Prog.history,Prog.allowed]
    induction n generalizing a s with
    | zero => exact .nil _ _
    | succ n hk =>
      rw [Prog.iter, Prog.historyLoop]
      exact ((ih _ _).seq (hk _ _)).weaken fun ok => Bool.and_eq_true_iff.mpr ⟨ok,ok⟩
  | call _ ih => exact ih a s

end Lorenz.Static

namespace Lorenz.Named
open Static Store Ledger

/-- Includes arbitrary implementations of the interface, not just the
code selected when the caller was checked. -/
theorem Signature.Implementation.conserves {b : Signature} (f : b.Implementation)
    (x : b.Input) (s : Nat) (tag : String) :
    (layout b.results).measure.units (f.code.run sem x s).1 tag +
      total spend tag (f.code.history sem observe x s) = (layout b.params).measure.units x tag :=
  (f.shaped.accounts x s tag).spent (Prog.allowed_of_internal f.internal .pool)

/-- A procedure can fund every local movement, including temporary
shares, from its input. The final aggregate equals the returned units. -/
theorem Signature.Implementation.replay {b : Signature} (f : b.Implementation)
    (x : b.Input) (s : Nat) (tag : String) :
    Demand.replay (gates programGate tag (f.code.history sem observe x s))
      ((layout b.params).measure.units x tag) =
      some ((layout b.results).measure.units (f.code.run sem x s).1 tag) :=
  (f.shaped.accounts x s tag).replay

theorem Signature.Implementation.spend_le {b : Signature} (f : b.Implementation)
    (x : b.Input) (s : Nat) (tag : String) :
    total spend tag (f.code.history sem observe x s) ≤ (layout b.params).measure.units x tag :=
  f.conserves x s tag ▸ Nat.le_add_left _ _

end Lorenz.Named
