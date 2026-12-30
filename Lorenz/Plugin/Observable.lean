import Lorenz.Plugin.Agreement
import Lorenz.Stream.Fusion.Recognize
import Lorenz.Stream.Until

/-!
# Compare the output offered by a plugin

A final checkpoint can change the pending suffix on failure. No caller
of a plugin service receives this suffix. A successful offer must still
contain exactly the same words, even when refused. This comparison never
changes the provider that is priced, compiled or run.
-/
namespace Lorenz.Plugin.Observable
open Scalar Lorenz.Stream Lorenz.Stream.Fold

private def offer (result : List Word × Word) : Option (List Word) :=
  if result.2 != 0 then some result.1 else none

private def see (test : Expr) (f : Frame) := offer (f.output.reverse,test.eval f.env)

private def RejectsZero (test : Expr) : Prop :=
  ∀ env, env "$result" = 0 → test.eval env = 0

private theorem settle (s : Sink) (keep valid : Word) (ok : keep = 0 → valid = 0) :
    offer ((s.finish keep).data.reverse, valid) = offer (s.data.reverse, valid) := by
  by_cases h : keep = 0
  · simp [offer,ok h]
  · rw [Sink.finish_data]
    simp only [h,ite_false]

private theorem terminal (test : Expr) (safe : RejectsZero test) (p : Block) (keep valid : Expr)
    (ok : ∀ env, (keep.eval env != 0) = (valid.eval env != 0)) (rs : Readers) (f : Frame) :
    see test (exec rs (.seq (.seq p (.step (.finish keep))) (.step (.assign "$result" valid))) f) =
    see test (exec rs (.seq p (.step (.assign "$result" valid))) f) := by
  have done (g : Frame) :
      see test ((Act.assign "$result" valid).apply ((Act.finish keep).apply g)) =
      see test ((Act.assign "$result" valid).apply g) := by
    apply settle g.sink (keep.eval g.env) (test.eval (g.write "$result" (valid.eval g.env)).env)
    intro h
    apply safe
    have eq := ok g.env
    simp [h] at eq
    simp [Frame.env_write,eq]
  have halt (g : Frame) : ((Act.finish keep).apply g).stopped = g.stopped := rfl
  cases he : p.exits <;> cases hs : (exec rs p f).stopped <;>
    simp only [exec_seq,Block.exits,he,hs,Bool.or_false,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,ite_false,ite_true,exec_step,halt,done]

private abbrev Checkpoint (test : Expr) :=
  (b : Block) → Check {p : Block // ∀ rs f, see test (exec rs b f) = see test (exec rs p f)}

private def strip (test : Expr) (safe : RejectsZero test) : Checkpoint test
  | .seq (.seq p (.step (.finish keep))) (.step (.assign "$result" valid)) => do
    let ⟨eq⟩ ← Identity.sameCondition [] keep valid
    return ⟨.seq p (.step (.assign "$result" valid)),
      terminal test safe p keep valid (fun env => eq env env (by intro x y h; cases h; rfl))⟩
  | b => return ⟨b,fun _ _ => rfl⟩

private abbrev Simplify (test : Expr) :=
  (b : Block) → Check {p : Block // ∀ rs f, f.stopped = false →
    see test (exec rs b f) = see test (exec rs p f)}

private def simplify (fuse : Bool) (test : Expr) (safe : RejectsZero test) :
    Simplify test := fun b => do
  let ⟨x,hx⟩ ← strip test safe b
  if fuse && Fusion.candidate x then
    if let some ⟨y,hy⟩ ← optional (Fusion.combine test safe x) then
      return ⟨y,fun rs f live => (hx rs f).trans (hy rs f live)⟩
  return ⟨x,fun rs f _ => hx rs f⟩

/-- A record reader validates its shape in an outer conditional. Only
descend into terminal positions, never into a scan or a shared prefix. -/
private def normalize (fuse : Bool) (test : Expr) (safe : RejectsZero test) : Simplify test
  | .branch (.cond shape) yes no => do
    let ⟨y,hy⟩ ← simplify fuse test safe yes
    let ⟨n,hn⟩ ← simplify fuse test safe no
    return ⟨.branch (.cond shape) y n,by
      intro rs f live
      rw [exec_if,exec_if]
      split
      · exact hy rs f live
      · exact hn rs f live⟩
  | b => simplify fuse test safe b

/-- Evaluate a client predicate at a failed result. The client can only
name the result. Record guards may also inspect lengths, but a choice of
two equal values is independent of its test. -/
private def atZero : (e : Expr) → Option {v : Word // ∀ env, env "$result" = 0 → e.eval env = v}
  | .lit w => some ⟨w,fun _ _ => rfl⟩
  | .var "$result" => some ⟨0,fun _ h => h⟩
  | .unary op x => do
    let ⟨v,hv⟩ ← atZero x
    return ⟨op.eval v,fun env h => congrArg op.eval (hv env h)⟩
  | .bin op x y => do
    let ⟨a,ha⟩ ← atZero x
    let ⟨b,hb⟩ ← atZero y
    return ⟨op.eval a b,fun env h => congr (congrArg op.eval (ha env h)) (hb env h)⟩
  | .select t x y => do
    let ⟨a,ha⟩ ← atZero x
    let ⟨b,hb⟩ ← atZero y
    if eq : a = b then
      return ⟨b,by
        intro env h
        change (if t.eval env != 0 then x.eval env else y.eval env) = b
        simp [ha env h,hb env h,eq]⟩
    let ⟨v,hv⟩ ← atZero t
    return ⟨if v != 0 then a else b,by
      intro env h
      change (if t.eval env != 0 then x.eval env else y.eval env) = _
      rw [ha env h,hb env h,hv env h]⟩
  | _ => none

private theorem accept (test : Expr) (p : Block) (closed : p.exits = false)
    (rs : Readers) (f : Frame) :
    see (.var "$result") (exec rs (.seq p (.step (.assign "$result" test))) f) =
      see test (exec rs p f) := by
  simp only [exec_seq,closed,Bool.false_and,Bool.false_eq_true,ite_false,exec_step,Act.apply]
  change offer (_, (Frame.write _ _ _).env "$result") = _
  simp only [Frame.env_write,eq_self,ite_true]
  rfl

/-- Keep an explicit client predicate in the comparison. If it can
turn zero into acceptance, the original pending suffix may be visible. -/
private def withPredicate (fuse : Bool) : Identity.NormalizeLive offer
  | .seq body (.step (.assign "$result" test)) => do
    let some ⟨v,hv⟩ := atZero test | failure
    if h : v = 0 then
      let ⟨x,hx⟩ ← normalize fuse test (fun env z => (hv env z).trans h) body
      if closed : body.exits = false ∧ x.exits = false then
        return ⟨.seq x (.step (.assign "$result" test)),fun rs f live =>
          (accept _ _ closed.1 rs f).trans ((hx rs f live).trans (accept _ _ closed.2 rs f).symm)⟩
      else failure
    else failure
  | _ => failure

private def checkpoint : Block → Bool
  | .seq (.seq _ (.step (.finish _))) (.step (.assign "$result" _)) => true
  | _ => false

private def eligible (fuse : Bool) (p : Block) : Bool :=
  if !fuse then checkpoint p else
    match p with
    | .seq (.seq prior (.step (.finish _))) ret => Fusion.candidate (.seq prior ret)
    | _ => Fusion.candidate p

private def candidate (fuse : Bool) : Block → Bool
  | .branch (.cond _) yes no => eligible fuse yes || eligible fuse no
  | b => eligible fuse b

private def wrapped (fuse : Bool) : Block → Bool
  | .seq body (.step (.assign "$result" _)) => candidate fuse body
  | _ => false

def AllOffers (a b : Entry) : Prop :=
  a.service.readers = b.service.readers ∧ a.service.params = b.service.params ∧
    ∀ rs args, a.offer rs args = b.offer rs args

private def attempt (fuse : Bool) (a b : Entry) : Option (PLift (AllOffers a b)) := do
  let norm : Identity.NormalizeLive offer ←
    if candidate fuse a.provider.body || candidate fuse b.provider.body then
      some (normalize fuse (.var "$result") (fun _ h => h))
    else if wrapped fuse a.provider.body || wrapped fuse b.provider.body then
      some (withPredicate fuse)
    else none
  let ⟨rd,words,eq⟩ ← (Identity.compareLive a.provider b.provider offer norm).toOption.join
  return ⟨rd,words,eq⟩

/-- Try terminal checkpoints before the larger validation proof.
Neither alternative changes the provider used for pricing or execution. -/
def allOffers? (a b : Entry) : Option (PLift (AllOffers a b)) :=
  attempt false a b <|> attempt true a b

def compare? (a b : Entry) : Option (PLift (a.service.Same b.service)) := do
  let ⟨rd,words,eq⟩ ← allOffers? a b
  return ⟨⟨rd,words,fun rs args _ _ => eq rs args⟩⟩

end Lorenz.Plugin.Observable
