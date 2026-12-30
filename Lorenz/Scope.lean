import Lorenz.Check
import Lorenz.WordFlow

/-!
# Named linear contexts

Names disappear at elaboration. A context becomes a nested product, with
one occurrence of each owner. Moving a value to the front is a reversible
permutation. A branch can change the shape, but its continuations must
agree on the shape of every live value.
-/
namespace Lorenz.Named
open Static Store

abbrev Code (a b : Kind) := Block a.measure b.measure
def liftEdit {a b : Kind} (e : Edit a b) : Code a b := .prim (.edit e)

def observedEdit {a b : Kind} (f : a.denote → b.denote)
    (same : ∀ x, b.measure.totals (f x) = a.measure.totals x)
    (flow : Fact.Flow)
    (sound : ∀ x, Fact.Describes flow (a.measure.view x) (b.measure.view (f x))) : Code a b :=
  let e : Edit a b := {
    apply := f, same, price := fun _ => 0, mono := fun _ => Nat.le_refl _
    actual := fun _ => 0, paid := fun _ => Nat.le_refl _
    formula := .lit 0, agrees := fun _ => rfl, flow, describes := sound }
  liftEdit e

def pureEdit {a b : Kind} (f : a.denote → b.denote)
    (same : ∀ x, b.measure.totals (f x) = a.measure.totals x) : Code a b :=
  observedEdit (a := a) (b := b) f same Fact.forget (fun _ => Fact.forget_sound _ _)

def rotate (a b c : Kind) : Code (.pair a (.pair b c)) (.pair b (.pair a c)) :=
  let op := observedEdit (a := .pair a (.pair b c)) (b := .pair b (.pair a c))
    (fun x => (x.2.1, x.1, x.2.2)) (by
      intro x
      simp [Kind.measure, Account.totals, pair, Nat.add_left_comm])
    (fun m => [.pair m.snd.fst (.pair m.fst m.snd.snd)])
    (by
      rintro ⟨x,y,z⟩ root m h
      change Fact.Holds root m (.pair _ (.pair _ _)) at h
      exact ⟨_,List.mem_singleton_self _,h.snd.fst,h.fst,h.snd.snd⟩)
  { op with owner? := some ⟨.rotate, fun _ _ => rfl⟩ }

def typeName : Kind → String
  | .unit => "unit"
  | .buffer => "array"
  | .pending => "pending"
  | .word => "word"
  | .saved => "saved"
  | .quota tag => s!"quota({tag})"
  | .writer => "writer"
  | .sealed tag _ => tag
  | .sum a b => s!"({typeName a} | {typeName b})"
  | .pair a b => s!"({typeName a}, {typeName b})"

structure Pick (xs : Fields) (k : Kind) where
  rest : Fields
  take : Code (layout xs) (.pair k (layout rest))
  put : Code (.pair k (layout rest)) (layout xs)

def pick (name : String) (k : Kind) : (xs : Fields) → Except String (Pick xs k)
  | [] => .error s!"unknown or consumed owner '{name}'"
  | (key,t)::xs => do
    if key == name then
      if h : t = k then
        return (by subst t; exact ⟨xs, .skip, .skip⟩)
      throw s!"'{name}' has type {typeName t}, expected {typeName k}"
    let p ← pick name k xs
    return ⟨(key,t)::p.rest,
      .seq (.second p.take) (rotate t k (layout p.rest)),
      .seq (rotate k t (layout p.rest)) (.second p.put)⟩

def fresh (xs : Fields) (name : String) : Except String Unit := do
  if xs.any (·.1 == name) then throw s!"'{name}' is already live"

def names : Fields → List String
  | [] => []
  | (key,.word)::xs | (key,.saved)::xs => key :: names xs
  | (key,.buffer)::xs => s!"len({key})" :: s!"{key}.spare" :: names xs
  | (key,.quota _)::xs => s!"{key}.balance" :: names xs
  | (key,.pending)::xs => s!"{key}.width" :: names xs
  | _::xs => names xs

def bindBuffer (env : Scalar.Env) (key : String) (b : Buffer) : Scalar.Env :=
  let withLen := Scalar.put env s!"len({key})" (BitVec.ofNat 32 b.data.length)
  Scalar.put withLen s!"{key}.spare" (BitVec.ofNat 32 b.spare)

def env : (xs : Fields) → Value xs → Scalar.Env
  | [] => fun _ _ => 0
  | (key,.word)::xs => fun v => Scalar.put (env xs v.2) key v.1
  | (key,.saved)::xs => fun v => Scalar.put (env xs v.2) key v.1.value
  | (key,.buffer)::xs => fun v => bindBuffer (env xs v.2) key v.1
  | (key,.quota _)::xs => fun v => Scalar.put (env xs v.2) s!"{key}.balance" (BitVec.ofNat 32 v.1.balance)
  | (key,.pending)::xs => fun v => Scalar.put (env xs v.2) s!"{key}.width" (BitVec.ofNat 32 v.1.width)
  | _::xs => fun v => env xs v.2

/-- The projection preserves lexical shadowing and each word observation,
including the wrapping length and spare-capacity conversions. -/
theorem owner_env (xs : Fields) (v : Value xs) :
    Owner.Plan.env xs ((layout xs).measure.view v) = env xs v := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨key,k⟩ := t
    obtain ⟨a,b⟩ := v
    change Owner.Plan.env ((key,k)::xs) (.pair (k.measure.view a) ((layout xs).measure.view b)) = _
    cases k <;> simp only [Owner.Plan.env, ih, env, bindBuffer, Kind.measure, wordSize,
      savedSize, bufferSize, pendingSize, quotaSize, Fact.Tree.get]
    case word => change Word at a; simp
    case saved => simp

/-- A view borrows a buffer for the duration of an expression. The size
proof lets several reader arguments share a bound, even when they alias. -/
structure Reader (xs : Fields) where
  read : Value xs → List Word
  bound : ∀ v, (read v).length ≤ (layout xs).measure.size v
  lengthMark : Fact.Mark → Fact.Mark
  marked : ∀ v root m, Fact.Holds root m ((layout xs).measure.view v) →
    Fact.Holds root (lengthMark m) (.atom (read v).length)
  pos : Nat
  exposes : ∀ v, Owner.Plan.read pos ((layout xs).measure.view v) = read v

def reader (name : String) : (xs : Fields) → Except String (Reader xs)
  | [] => .error s!"missing reader '{name}'"
  | (key,k)::xs => do
    if name == key then
      if h : k = .buffer then
        return (by
          subst k
          exact ⟨fun v => v.1.data, fun _ => Nat.le_add_right _ _, fun m => m.fst.snd.size,
            fun _ _ _ h => h.fst.snd.size, 0, fun _ => rfl⟩)
      throw s!"'{name}' is not a buffer"
    let r ← reader name xs
    return ⟨fun v => r.read v.2, fun v => Nat.le_trans (r.bound v.2) (Nat.le_add_left _ _),
      fun m => r.lengthMark m.snd, fun v root m h => r.marked v.2 root m.snd h.snd,
      r.pos + 1, fun v => r.exposes v.2⟩

def inputs (rs : List (Reader xs)) (v : Value xs) := rs.map (fun r => r.read v)

theorem inputs_bound (rs : List (Reader xs)) (v : Value xs) :
    ∀ bs ∈ inputs rs v, bs.length ≤ (layout xs).measure.size v := by
  intro bs h
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  exact r.bound v

/-- Transport literal and parameter amounts through the same lookup as
the word evaluator. Size projections return 32-bit words and may wrap.
A bound on their original natural value is therefore insufficient. -/
private def readMark (key : String) : Fields → Fact.Mark → Fact.Mark
  | [], _ => .unknown
  | (x,.word)::xs, m | (x,.saved)::xs, m =>
    if key = x then m.fst else readMark key xs m.snd
  | (x,.buffer)::xs, m =>
    if key = s!"{x}.spare" then Transfer.asWord m.fst.fst
    else if key = s!"len({x})" then Transfer.asWord m.fst.snd.size
    else readMark key xs m.snd
  | (x,.quota _)::xs, m =>
    if key = s!"{x}.balance" then Transfer.asWord m.fst else readMark key xs m.snd
  | (x,.pending)::xs, m =>
    if key = s!"{x}.width" then Transfer.asWord m.fst.fst else readMark key xs m.snd
  | _::xs, m => readMark key xs m.snd

private theorem readMark_sound (key : String) (xs : Fields) (v : Value xs)
    {root : Fact.Tree} {m : Fact.Mark} (h : Fact.Holds root m ((layout xs).measure.view v)) :
    Fact.Holds root (readMark key xs m) (.atom (env xs v key).toNat) := by
  induction xs generalizing m with
  | nil => simp [readMark, Fact.Holds]
  | cons t xs ih =>
    obtain ⟨x,k⟩ := t
    obtain ⟨a,b⟩ := v
    change Fact.Holds root m (.pair (k.measure.view a) ((layout xs).measure.view b)) at h
    have rest := ih b h.snd
    cases k
    case word | saved =>
      by_cases eq : key = x
      · simp only [readMark, env, Scalar.put, eq, eq_self, ite_true]; exact h.fst
      · simp only [readMark, env, Scalar.put, eq, ite_false]; exact rest
    case buffer =>
      change Fact.Holds root m (.pair (.pair (.atom a.spare) (.words a.data)) _) at h
      by_cases spare : key = s!"{x}.spare"
      · simp only [readMark, env, bindBuffer, Scalar.put, ite_eq_left spare]
        exact Transfer.asWord_ok h.fst.fst
      · by_cases len : key = s!"len({x})"
        · simp only [readMark, env, bindBuffer, Scalar.put, ite_eq_right spare, ite_eq_left len]
          exact Transfer.asWord_ok h.fst.snd.size
        · simp only [readMark, env, bindBuffer, Scalar.put, ite_eq_right spare, ite_eq_right len]
          exact rest
    case quota =>
      by_cases eq : key = s!"{x}.balance"
      · simp only [readMark, env, Scalar.put, ite_eq_left eq]
        exact Transfer.asWord_ok h.fst
      · simp only [readMark, env, Scalar.put, ite_eq_right eq]; exact rest
    case pending =>
      by_cases eq : key = s!"{x}.width"
      · simp only [readMark, env, Scalar.put, ite_eq_left eq]
        exact Transfer.asWord_ok h.fst.fst
      · simp only [readMark, env, Scalar.put, ite_eq_right eq]; exact rest
    all_goals exact rest

private def exprMark (xs : Fields) (m : Fact.Mark) (e : Scalar.Expr) : Fact.Mark :=
  match Transfer.foldWord (fun k => readMark k xs m) 63 e with
  | some (a,_) => a
  | none => .unknown

private theorem exprMark_sound (xs : Fields) (v : Value xs) (e : Scalar.Expr)
    {root : Fact.Tree} {m : Fact.Mark} (h : Fact.Holds root m ((layout xs).measure.view v)) :
    Fact.Holds root (exprMark xs m e) (.atom (e.eval (env xs v)).toNat) := by
  unfold exprMark
  split
  · rename_i a rest eq
    exact (Transfer.foldWord_ok (fun k => readMark_sound k xs v h) eq).1
  · trivial

def word (xs : Fields) (e : Scalar.Expr) : Code (layout xs) (.pair .word (layout xs)) :=
  let eval : Edit (layout xs) (.pair .word (layout xs)) := {
    apply := fun v => (e.eval (env xs v), v)
    same := by intro v; simp [Kind.measure, Account.totals, pair, wordSize]
    price := fun _ => e.cost
    mono := fun _ => Nat.le_refl _
    actual := fun v => (e.run (env xs v)).2
    paid := fun v => e.paid (env xs v)
    formula := .lit e.cost
    flow := fun m => [.pair (exprMark xs m e) m]
    describes := fun v _ _ h => ⟨_, List.mem_singleton_self _, exprMark_sound xs v e h, h⟩
    preflight := some fun v fuel => (e.runWithin (env xs v) fuel).isSome
    preflight_ok := by
      intro test yes v n
      cases yes
      simp [Scalar.Expr.runWithin_spec, Scalar.limit]
    agrees := fun _ => rfl
  }
  { liftEdit eval with owner? := some ⟨.word xs e, by
    intro x s
    rw [Owner.Plan.eval, owner_env]
    rfl⟩ }

def guardWord (k : Kind) : Code (.pair .word k) (.sum k k) :=
  let op : Code (.pair .word k) (.sum k k) :=
    .seq (.tick 1) (observedEdit (a := .pair .word k) (b := .sum k k)
      (fun v => if BitVec.toNat v.1 = 0 then .inr v.2 else .inl v.2)
      (by intro v; by_cases h : BitVec.toNat v.1 = 0 <;> simp [h, Kind.measure, Account.totals, pair, wordSize, sum])
      Transfer.wordChoice (by
        rintro ⟨w,v⟩
        have ok := Transfer.wordChoice_ok w (k.measure.view v)
        change Fact.Describes Transfer.wordChoice (.pair (.atom (BitVec.toNat w)) (k.measure.view v))
          ((sum k.measure k.measure).view (if BitVec.toNat w = 0 then .inr v else .inl v))
        split
        · rename_i h
          simpa only [sum, Sum.elim_inr, ite_eq_left h] using ok
        · rename_i h
          simpa only [sum, Sum.elim_inl, ite_eq_right h] using ok))
  { op with owner? := some ⟨.guard, by
    rintro ⟨(w : Word),v⟩ s
    change some ((if w.toNat = 0 then Fact.Tree.inr _ else .inl _),Usage.tick 1) =
      some ((Kind.sum k k).measure.view (if w.toNat = 0 then Sum.inr v else .inl v), Usage.tick 1)
    by_cases h : w.toNat = 0 <;> simp only [h, ite_true, ite_false] <;> rfl⟩ }

def eraseWord (k : Kind) : Code (.pair .word k) k :=
  let op := observedEdit (a := .pair .word k) (b := k) (fun v => v.2)
    (by intro v; simp [Kind.measure, Account.totals, pair, wordSize])
    (fun m => [m.snd])
    (by
      rintro ⟨w,v⟩ root m h
      change Fact.Holds root m (.pair _ _) at h
      exact ⟨_,List.mem_singleton_self _,h.snd⟩)
  { op with owner? := some ⟨.erase, fun _ _ => rfl⟩ }

def unassoc (a b c : Kind) : Code (.pair a (.pair b c)) (.pair (.pair a b) c) :=
  .seq .swap (.seq (.first .swap) (.seq .assoc (.seq .swap (.first .swap))))

def updateWord (xs : Fields) (name : String) : Except String
    (Code (.pair .word (layout xs)) (layout xs)) := do
  if xs.lookup name == some Kind.saved then
    let p ← pick name .saved xs
    let set := observedEdit (a := .pair .word .saved) (b := .saved)
      (fun v => ⟨v.1⟩) (by intro v; rfl)
      (fun m => [m.fst]) (by
        rintro ⟨x,y⟩ root m h
        change Fact.Holds root m (.pair _ _) at h
        exact ⟨_,List.mem_singleton_self _,h.fst⟩)
    let set := { set with owner? := some ⟨.replace, fun _ _ => rfl⟩ }
    return .seq (.second p.take) (.seq
      (unassoc .word .saved (layout p.rest)) (.seq (.first set) p.put))
  let p ← pick name .word xs
  let set := observedEdit (a := .pair .word .word) (b := .word)
    (fun v => v.1) (by intro v; rfl)
    (fun m => [m.fst]) (by
      rintro ⟨x,y⟩ root m h
      change Fact.Holds root m (.pair _ _) at h
      exact ⟨_,List.mem_singleton_self _,h.fst⟩)
  let set := { set with owner? := some ⟨.replace, fun _ _ => rfl⟩ }
  return .seq (.second p.take) (.seq
    (unassoc .word .word (layout p.rest)) (.seq (.first set) p.put))

/-- Extract any set of distinct owners in the callee's chosen order. -/
structure Partition (xs take : Fields) where
  rest : Fields
  separate : Code (layout xs) (.pair (layout take) (layout rest))

def separate (xs : Fields) : (take : Fields) → Except String (Partition xs take)
  | [] => return ⟨xs, .seq .unit .swap⟩
  | (key,k) :: more => do
    let p ← pick key k xs
    let q ← separate p.rest more
    return ⟨q.rest, .seq p.take (.seq (.second q.separate)
      (unassoc k (layout more) (layout q.rest)))⟩

def joinFields (xs ys : Fields) :
    Code (.pair (layout xs) (layout ys)) (layout (xs ++ ys)) :=
  match xs with
  | [] => .seq .swap .ununit
  | _::xs => .seq .assoc (.second (joinFields xs ys))

def permute (xs ys : Fields) : Except String (Code (layout xs) (layout ys)) := do
  if h : xs = ys then return (by subst ys; exact .skip)
  if xs.length != ys.length then
    throw s!"different live owners {xs.map Prod.fst} and {ys.map Prod.fst}"
  let p ← separate xs ys
  if h : p.rest = [] then
    let code : Code (layout xs) (.pair (layout ys) .unit) :=
      (show Code (layout xs) (.pair (layout ys) (layout [])) from h ▸ p.separate)
    return .seq code .ununit
  throw s!"unconsumed owners {p.rest.map Prod.fst}"

def discard (xs : Fields) (key : String) : Except String
    (Σ rest : Fields, Code (layout xs) (layout rest)) := do
  let p ← pick key .word xs
  return ⟨p.rest, .seq p.take (eraseWord (layout p.rest))⟩

end Lorenz.Named
