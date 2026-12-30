import Lorenz.Wasm.Ceiling.Semantics

/-!
# Check a proposed bound by cutting control flow at selected instructions

A point describes a set of possible local values, with an empty stack
and a balance of instructions remaining. From the start and from every
point, check all paths until another point or the end of the function.
A transfer must leave enough to pay the next point's full balance.

There is no assumption about where a compiler puts its loops. A missing
point or an insufficient search depth leaves a `False` obligation. Only
the proof search has a depth parameter. The execution theorem quantifies
over every finite prefix.
-/
namespace Lorenz.Wasm.Ceiling

structure Point where
  pc : Nat
  invariant : Env → Prop
  bill : Env → Nat

abbrev Map := List Point

def locate : Map → Nat → Option Point
  | [], _ => none
  | p::ps, i => if i = p.pc then some p else locate ps i

theorem locate_spec {ps : Map} {i : Nat} {p : Point} (h : locate ps i = some p) :
    p ∈ ps ∧ i = p.pc := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    simp only [locate] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self,by assumption⟩
    · exact ⟨List.mem_cons_of_mem q (ih h).1,(ih h).2⟩

/-- Split only on actual control decisions. In particular, the host
may return any word independently at each invocation. -/
def Action.require (done : Prop) (go : Frame → Prop) : Action → Prop
  | .bad => False
  | .stop => done
  | .resume s => go s
  | .branch test yes no => (test ≠ 0 → go yes) ∧ (test = 0 → go no)
  | .read k => ∀ v, go (k v)

private theorem Action.require_advance {done : Prop} {go : Frame → Prop} {a : Action}
    (h : a.require done go) (v : Word) :
    match a.advance v with
    | none => done
    | some t => go t := by
  cases a with
  | bad => contradiction
  | stop | resume => exact h
  | read => exact h v
  | branch test yes no =>
    simp only [require] at h
    by_cases z : test = 0
    · simpa only [advance,ite_eq_left z] using h.2 z
    · simpa only [advance,ite_eq_right z] using h.1 z

def Point.accept (p : Point) (s : Frame) (spent budget : Nat) : Prop :=
  s.stack = [] ∧ p.invariant s.env ∧ spent + p.bill s.env ≤ budget

def check (code : List Op) (ps : Map) (budget : Nat) : Nat → Frame → Nat → Prop
  | 0, _, _ => False
  | depth+1, s, spent =>
    match code[s.pc]? with
    | none => spent ≤ budget
    | some op =>
      (act s.pc s.env op s.stack).require (spent+1 ≤ budget) fun t =>
        match locate ps t.pc with
        | none => check code ps budget depth t (spent+1)
        | some p => p.accept t (spent+1) budget

def Point.valid (code : List Op) (ps : Map) (depth : Nat) (p : Point) : Prop :=
  ∀ e, p.invariant e → check code ps (p.bill e) depth ⟨p.pc,e,[]⟩ 0

def Closed (code : List Op) (ps : Map) (depth : Nat) : Prop :=
  ∀ p ∈ ps, p.valid code ps depth

private theorem first {code : List Op} {ps : Map} {budget depth spent : Nat} {s : Frame}
    (h : check code ps budget depth s spent) :
    spent + (if code[s.pc]?.isSome then 1 else 0) ≤ budget := by
  induction depth generalizing s spent with
  | zero => contradiction
  | succ d ih =>
    rw [check] at h
    cases got : code[s.pc]? with
    | none => simpa [got] using h
    | some op =>
      rw [got] at h
      dsimp only at h
      have follows := Action.require_advance h 0
      simp only [Option.isSome_some, ite_true]
      split at follows
      · exact follows
      · split at follows
        · have := ih follows
          omega
        · have := follows.2.2
          omega

theorem check.prefix {code : List Op} {ps : Map} {bound : Nat}
    (closed : Closed code ps bound) {s : Frame} {k : Nat} (path : Prefix code s k)
    {budget depth spent : Nat} (h : check code ps budget depth s spent) :
    spent + k ≤ budget := by
  induction path generalizing budget depth spent with
  | nil =>
    have := first h
    omega
  | last got =>
    have := first h
    simpa [got] using this
  | @step s t op got v moved n rest ih =>
    cases depth with
    | zero => contradiction
    | succ d =>
      rw [check,got] at h
      dsimp only at h
      have follows := Action.require_advance h v
      rw [moved] at follows
      dsimp only at follows
      split at follows
      · have := ih follows
        omega
      · rename_i p found
        obtain ⟨mem,eq⟩ := locate_spec found
        obtain ⟨empty,ok,paid⟩ := follows
        have again := closed p mem t.env ok
        have same : (⟨p.pc,t.env,[]⟩ : Frame) = t := by rw [← eq,← empty]
        rw [same] at again
        have := ih again
        omega

/-- The facts and balances may remember the original length even after
the corresponding local has changed. This requires no runtime storage. -/
theorem coversBy {entry : Entry} {ps : Nat → Map} {bound N : Nat} {price : Nat → Nat}
    (closed : ∀ n ≤ N, Closed entry.code (ps n) bound)
    (init : ∀ (n : Word) (args : List Word), n.toNat ≤ N → args.length + 1 = entry.arity →
      check entry.code (ps n.toNat) (price n.toNat) bound (initial (n::args)) 0) :
    CoversBy entry N price := by
  intro n args valid arity k path
  simpa using check.prefix (closed _ valid) path (init n args valid arity)

theorem covers {entry : Entry} {ps : Map} {bound N budget : Nat}
    (closed : Closed entry.code ps bound)
    (init : ∀ (n : Word) (args : List Word), n.toNat ≤ N → args.length + 1 = entry.arity →
      check entry.code ps budget bound (initial (n::args)) 0) :
    Covers entry N budget :=
  coversBy (ps := fun _ => ps) (price := fun _ => budget) (fun _ _ => closed) init

end Lorenz.Wasm.Ceiling
