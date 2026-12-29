import Lorenz.Gates

/-!
# Metered evaluation of storage terms

A receipt is evidence about the reference interpreter and its history.
Exhausting the checker's own allowance never establishes a Lorenz-level result.
Scalar, loan and stream meters can check the remaining draw before execution.
-/
namespace Lorenz.Evaluate
open Store

structure Receipt (p : Code α β) (a : α) (s : Nat) where
  out : β × Usage
  log : List Event
  left : Nat
  exactRun : p.run sem a s = out
  exactLog : p.history sem observe a s = log

def allowance := 6000000
def editLimit := 250000

private def spend (fuel n : Nat) : Except String Nat :=
  if n ≤ fuel then .ok (fuel - n)
  else .error "inconclusive: checker work limit reached"

/-- Buffer contents are lists. A push, trim or append revisits the
existing prefix even when Lorenz's abstract allocation is unchanged. Charge
one checker unit per pair of old words and one per new suffix word. -/
private def copyCost (b : Buffer) (width : Nat := 0) :=
  (b.data.length + 1) / 2 + width

private def tooLarge {i j : Static.Kind} (e : Static.Edit i j) (x : i.denote)
    (s cap : Nat) (m : Mode) (short : ¬e.actual x ≤ min cap (m.draw.getD cap)) :
    Fault (.prim (.edit e)) x s m :=
  match m with
  | .budget n k =>
    if le : n ≤ cap then
      .word e x s n k (by simpa only [Mode.draw,Option.getD,Nat.min_eq_right le] using short)
    else .limit s!"inconclusive: word evaluation exceeds checker limit of {cap} steps"
  | .profile (some n) =>
    if n ≤ cap then .limit s!"word evaluation exceeds {n} available steps"
    else .limit s!"inconclusive: word evaluation exceeds checker limit of {cap} steps"
  | _ => .limit s!"inconclusive: word evaluation exceeds checker limit of {cap} steps"

private def before : {α β : Type} → (op : Op α β) → (a : α) → (s : Nat) → (m : Mode) →
    Nat → Except (Fault (.prim op) a s m) Nat
  | _, _, .edit (a := k) e, x, s, m, fuel => do
    -- Constant prices need no traversal of the live owners.
    let price := match e.formula with
      | .lit n => n
      | _ => e.price (k.measure.size x)
    let cap := min editLimit fuel
    match eq : e.preflight with
    | some test =>
      let limit := min cap (m.draw.getD cap)
      if price > limit then
        if short : test x limit ≠ true then
          throw (tooLarge e x s cap m (fun ok => short ((e.preflight_ok _ eq x limit).mpr ok)))
      return fuel
    | none =>
      if price > cap then
        throw (.limit s!"inconclusive: edit ceiling {price} exceeds checker limit of {cap} steps")
      return fuel
  | _, _, .push _, b, _, _, fuel | _, _, .pushWord, (b,_), _, _, fuel
  | _, _, .trim, b, _, _, fuel => (spend fuel (copyCost b)).mapError .limit
  | _, _, .write, (p,_), _, _, fuel | _, _, .fill _, p, _, _, fuel
  | _, _, .fillSaved, (p,_), _, _, fuel => (spend fuel (copyCost p.buf p.width)).mapError .limit
  | _, _, _, _, _, _, fuel => .ok fuel

/-- Preflight bounds an edit before execution. Debit the actual receipt
afterwards, so repeated cold branches cannot exhaust the work allowance
on the strength of their static ceilings alone. -/
private def debitEdit : {α β : Type} → Op α β → Usage → Nat → Except String Nat
  | _, _, .edit _, u, fuel => spend fuel u.steps.peak
  | _, _, _, _, fuel => .ok fuel

private def chain {x : Code α β} {y : Code β γ} {a : α} {s : Nat}
    (first : Receipt x a s)
    (second : Receipt y first.out.1 (first.out.2.cells.remaining s)) :
    Receipt (.seq x y) a s :=
  ⟨(second.out.1, first.out.2.seq second.out.2), first.log ++ second.log, second.left,
    by simp only [Prog.run,Prog.thenRun,first.exactRun,second.exactRun],
    by simp only [Prog.history,first.exactRun,first.exactLog,second.exactLog]⟩

/-- Successful runs pay each gate checked in the chosen mode. -/
structure Funded (p : Code α β) (a : α) (s : Nat) (m : Mode) extends Receipt p a s where
  paid : m.Paid s out.2

theorem Funded.admitted {p : Code α β} {a : α} {s n k : Nat}
    (r : Funded p a s (.budget n k)) : p.admit sem a ⟨n,s,k⟩ = some r.out :=
  (Prog.admit_iff valid _ _ _ _).mpr ⟨r.exactRun,r.paid⟩

abbrev Result (p : Code α β) (a : α) (s : Nat) (m : Mode) :=
  Except (Fault p a s m) (Funded p a s m)

abbrev Execute (p : Code α β) :=
  (a : α) → (s : Nat) → (m : Mode) → Nat → Result p a s m

private def finish {x : Code α β} {y : Code β γ} {a : α} {s : Nat} {m : Mode}
    (r : Funded x a s m)
    (next : Result y r.out.1 (r.out.2.cells.remaining s) (m.after r.out.2)) :
    Result (.seq x y) a s m := do
  let t ← next.mapError (.lift (Deficit.right r.exactRun r.paid))
  have valid : r.out.2.Valid := r.exactRun ▸ Prog.run_valid Store.valid x a s
  return ⟨chain r.toReceipt t.toReceipt,Mode.paid_seq valid r.paid t.paid⟩

private def many (p : Code α α) (step : Execute p) : (n : Nat) → Execute (.loop n p)
  | 0, a, s, m, fuel => .ok ⟨⟨(a,.zero),[],fuel,rfl,rfl⟩,m.paid_zero s⟩
  | n+1, a, s, m, fuel => do
    let x ← (step a s m fuel).mapError (.lift (fun h => by
      have bad := Deficit.left (.loop n p) h
      cases m <;> exact bad))
    let r ← (finish x (many p step n x.out.1 (x.out.2.cells.remaining s)
      (m.after x.out.2) x.left)).mapError (.lift (fun h => by cases m <;> exact h))
    return ⟨⟨r.out,r.log,r.left,r.exactRun,r.exactLog⟩,r.paid⟩

private def pureStep (p : Code α β) (a : α) (s : Nat) (m : Mode) (fuel : Nat)
    (zero : (p.run sem a s).2 = .zero) : Result p a s m := do
  let t := p.trace sem observe a s
  return ⟨⟨t.1,t.2,← (spend fuel 1).mapError .limit,
    by simp [t,Prog.trace_eq],by simp [t,Prog.trace_eq]⟩,by
      simpa only [t,Prog.trace_eq,zero] using m.paid_zero s⟩

def evaluate {α β} : (p : Code α β) → Execute p
  | .prim op, a, s, m, fuel => do
    let left ← before op a s m (← (spend fuel 1).mapError .limit)
    let r := sem op a s
    if ok : m.Paid s r.2 then
      let rest ← (debitEdit op r.2 left).mapError .limit
      return ⟨⟨r,(observe op a s r).toList,rest,rfl,rfl⟩,ok⟩
    else throw ((Gate.prim op a s).reject ok)
  | .seq x y, a, s, m, fuel => do
    let r ← (evaluate x a s m fuel).mapError (.lift (Deficit.left y))
    finish r (evaluate y r.out.1 (r.out.2.cells.remaining s) (m.after r.out.2) r.left)
  | .first p, (a,b), s, m, fuel => do
    let r ← (evaluate p a s m fuel).mapError (.lift (Deficit.first b))
    return ⟨⟨((r.out.1,b),r.out.2),r.log,r.left,by simp [Prog.run,r.exactRun],r.exactLog⟩,r.paid⟩
  | .branch x _, .inl a, s, m, fuel => do
    let r ← (evaluate x a s m fuel).mapError (.lift (fun h => by cases m <;> exact h))
    return ⟨⟨r.out,r.log,r.left,r.exactRun,r.exactLog⟩,r.paid⟩
  | .branch _ y, .inr b, s, m, fuel => do
    let r ← (evaluate y b s m fuel).mapError (.lift (fun h => by cases m <;> exact h))
    return ⟨⟨r.out,r.log,r.left,r.exactRun,r.exactLog⟩,r.paid⟩
  | .loop n p, a, s, m, fuel => many p (evaluate p) n a s m fuel
  | .call p, a, s, m, fuel => do
    if ok : m.Paid s Prog.dispatch then
      let r ← (evaluate p a s (m.after Prog.dispatch) fuel).mapError (.lift (Deficit.call ok))
      return ⟨⟨(r.out.1,r.out.2.invoke),r.log,r.left,by simp [Prog.run,r.exactRun],r.exactLog⟩,
        Mode.paid_call ok r.paid⟩
    else throw ((Gate.dispatch p a s).reject ok)
  | .tick n, a, s, m, fuel => do
    if ok : m.Paid s (.tick n) then
      return ⟨⟨(a,.tick n),[],← (spend fuel 1).mapError .limit,rfl,rfl⟩,ok⟩
    else throw ((Gate.tick a s n).reject ok)
  | .skip, a, s, m, fuel => pureStep .skip a s m fuel rfl
  | .swap, a, s, m, fuel => pureStep .swap a s m fuel rfl
  | .unit, a, s, m, fuel => pureStep .unit a s m fuel rfl
  | .ununit, a, s, m, fuel => pureStep .ununit a s m fuel rfl
  | .assoc, a, s, m, fuel => pureStep .assoc a s m fuel rfl
  | .dist, a, s, m, fuel => pureStep .dist a s m fuel rfl
  | .inl, a, s, m, fuel => pureStep .inl a s m fuel rfl
  | .inr, a, s, m, fuel => pureStep .inr a s m fuel rfl

/-- Reuse the longest refusal-free prefix on the sequence spine. Larger
pools preserve its value, events and payment of every checked gate. -/
structure Schedule (p : Code α β) (a : α) (s : Nat) (m : Mode) where
  first : Funded p a s m
  again : (t : Nat) → s ≤ t → Nat → Result p a t m

private def cache {p : Code α β} {a : α} {s : Nat} {m : Mode} (r : Funded p a s m)
    (retry : (t : Nat) → s ≤ t → Nat → Result p a t m) : Schedule p a s m :=
  if h : Clear r.log then
    ⟨r,fun _ le fuel =>
      have same := stable p a le (r.exactLog.symm ▸ h)
      .ok ⟨⟨r.out,r.log,fuel,same.1.trans r.exactRun,same.2.trans r.exactLog⟩,
        Mode.paid_more r.paid le⟩⟩
  else ⟨r,retry⟩

def schedule {α β} : (p : Code α β) → (a : α) → (s : Nat) → (m : Mode) → Nat →
    Except (Fault p a s m) (Schedule p a s m)
  | .seq x y, a, s, m, fuel => do
    let prior ← (schedule x a s m fuel).mapError (.lift (Deficit.left y))
    let appendY {t} (r : Funded x a t m) : Result (.seq x y) a t m :=
      finish r (evaluate y r.out.1 (r.out.2.cells.remaining t) (m.after r.out.2) r.left)
    let first ← appendY prior.first
    return cache first (fun t le more =>
      ((prior.again t le more).mapError (.lift (Deficit.left y))).bind appendY)
  | p, a, s, m, fuel => do
    let r ← evaluate p a s m fuel
    return cache r (fun t _ more => evaluate p a t m more)

/-- A profile may describe a path even when there are too few cells to
admit it. A checker limit is the only possible interruption here. -/
private def profileLimit {p : Code α β} {a : α} {s : Nat} {steps : Option Nat} :
    Fault p a s (.profile steps) → String
  | .limit msg => msg
  | .denied _ impossible => False.elim impossible

def run (p : Code α β) (a : α) (s : Nat) (steps : Option Nat) (fuel : Nat) :
    Except String (Receipt p a s) :=
  ((evaluate p a s (.profile steps) fuel).mapError profileLimit).map Funded.toReceipt

structure Plan (p : Code α β) (a : α) (s : Nat) where
  first : Receipt p a s
  again : (t : Nat) → s ≤ t → Nat → Except String (Receipt p a t)

def prepare (p : Code α β) (a : α) (s : Nat) (steps : Option Nat) (fuel : Nat) :
    Except String (Plan p a s) := do
  let plan ← (schedule p a s (.profile steps) fuel).mapError profileLimit
  return ⟨plan.first.toReceipt,fun t le more =>
    ((plan.again t le more).mapError profileLimit).map Funded.toReceipt⟩

end Lorenz.Evaluate
