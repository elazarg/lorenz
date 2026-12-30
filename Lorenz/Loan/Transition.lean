import Lorenz.Loan.Pass
import Lorenz.ScalarExact

/-!
# Comparing stateful array visits

Read the emitted expression and each carried register through the edit. Both
visits use the same input slots for the current word and corresponding
registers. Equality of all these results gives an invariant for any suffix
of the array, including when a register is read only by the next visit.
-/
namespace Lorenz.Loan.Edit
open Scalar

/- Check reads before eliminating dead results. A temporary can cross
a branch only if both arms bind it. This pass also bounds traversal of
the original syntax, even when many occurrences share one subtree. -/
mutual
private def reads (keys : List String) (e : Expr) : Check Unit := do
  Scalar.visit
  match e with
  | .lit _ => pure ()
  | .var k => guard (keys.contains k)
  | .unary _ a => reads keys a
  | .bin _ a b => reads keys a; reads keys b
  | .select c a b => reads keys c; reads keys a; reads keys b
  | .call h args =>
    -- Symbolic calls substitute into their body. Check that body before
    -- substitution, including private formulas recovered by linking.
    let ⟨t,_⟩ ← h.formula .linked
    t.check .linked
    readArgs keys args

private def readArgs (keys : List String) : Args → Check Unit
  | .nil => pure ()
  | .cons a args => do reads keys a; readArgs keys args
end

private def bindings (keys : List String) (e : Edit) : Check (List String) := do
  Scalar.visit
  match e with
  | .skip => return keys
  | .assign k x =>
    reads keys x
    return k :: keys
  | .seq a b => bindings (← bindings keys a) b
  | .branch c a b =>
    reads keys c
    let yes ← bindings keys a
    let no ← bindings keys b
    -- Both arms extend the incoming list by a prefix. Intersect only
    -- new bindings so nested branches do not recheck the common suffix.
    let fresh := yes.take (yes.length - keys.length)
    return fresh.filter no.contains ++ keys

private def checkReads (e : Edit) (keys : List String) (out : Expr) : Check Unit := do
  reads (← bindings keys e) out

private def mode : Extraction := ⟨.linked, none⟩

/-- Pull one observation through the visit, sharing the scalar checker's
budget and its expansion checks at assignments and branches. -/
private def before (e : Edit) (tail : Formula) :
    Check {p : Formula // ∀ env, p.eval env = tail.eval (e.apply env)} :=
  match e with
  | .skip => pure ⟨tail, fun _ => rfl⟩
  | .assign k x => do
    Scalar.visit
    Formula.writeExpr mode k x tail
  | .seq a b => do
    Scalar.visit
    let ⟨q,hq⟩ ← before b tail
    let ⟨p,hp⟩ ← before a q
    return ⟨p, fun env => (hp env).trans (hq (a.apply env))⟩
  | .branch c a b => do
    Scalar.visit
    let ⟨p,hp⟩ ← before a tail
    let ⟨q,hq⟩ ← before b tail
    let ⟨t,ht⟩ ← Formula.chooseExpr mode c p q
    return ⟨t, by
      intro env
      rw [ht, hp, hq, apply]
      split <;> rfl⟩

/-- Slot zero is the incoming item. Missing registers cannot be
interpreted as zero since each initial environment is arbitrary. -/
private def project (key : String) (params : List String) (t : Term String) :
    Check {u : Term Nat // ∀ env x,
      t.eval (put env key x) = u.eval (values (x :: params.map env))} :=
  match t with
  | .lit v => pure ⟨.lit v, fun _ _ => rfl⟩
  | .var name =>
    if hit : name = key then
      pure ⟨.var 0, by intro env x; simp [Term.eval, put, hit, values]⟩
    else match slot : params.idxOf? name with
      | none => failure
      | some i => pure ⟨.var (i+1), by
        intro env x
        obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp slot
        simp [Term.eval, put, hit, values, List.getElem?_eq_getElem lt, eq]⟩
  | .unary op a => do
    let ⟨u,hu⟩ ← project key params a
    return ⟨.unary op u, fun env x => congrArg op.eval (hu env x)⟩
  | .bin op a b => do
    let ⟨u,hu⟩ ← project key params a
    let ⟨v,hv⟩ ← project key params b
    return ⟨.bin op u v, fun env x => congr (congrArg op.eval (hu env x)) (hv env x)⟩
  | .select c a b => do
    let ⟨w,hw⟩ ← project key params c
    let ⟨u,hu⟩ ← project key params a
    let ⟨v,hv⟩ ← project key params b
    return ⟨.select w u v, by intro env x; simp only [Term.eval, hw, hu, hv]⟩

private def observe (e : Edit) (key : String) (params : List String) (out : Expr) :
    Check {u : Term Nat // ∀ env x,
      out.eval (e.apply (put env key x)) = u.eval (values (x :: params.map env))} := do
  let ⟨source,eq⟩ ← out.symbol .linked
  source.check .linked
  let ⟨.value t,h⟩ ← before e (.value source) | failure
  t.check
  let ⟨u,hu⟩ ← project key params t
  return ⟨u, fun env x => (eq _).trans ((h (put env key x)).symm.trans (hu env x))⟩

private def compare (a b : Edit) (ka kb : String) (pa pb : List String) :
    (ra rb : List Expr) → Check (PLift (∀ (ea eb : Env) (x : Word),
      pa.map ea = pb.map eb →
      ra.map (·.eval (a.apply (put ea ka x))) = rb.map (·.eval (b.apply (put eb kb x)))))
  | [], [] => pure ⟨fun _ _ _ _ => rfl⟩
  | i :: is, j :: js => do
    let ⟨u,hu⟩ ← observe a ka pa i
    let ⟨v,hv⟩ ← observe b kb pb j
    if ok : u.equivalent v then
      let ⟨ih⟩ ← compare a b ka kb pa pb is js
      return ⟨by
        intro ea eb x agree
        rw [List.map_cons, List.map_cons, hu, hv, agree, Term.equivalent_sound ok,
          ih ea eb x agree]⟩
    else failure
  | _, _ => failure

/-- Compare one visit under corresponding register names and lift the
proof to every input length. Check at most 64 register pairs, with 2048
credits per side for syntax and helper terms. A single symbolic
budget covers both visits and every result, with the scalar contract
size limit on each term entering the solver. Failure is inconclusive. -/
def sameBy? (a b : Edit) (ka kb : String) (resultA resultB : Expr) (pa pb : List String) :
    Option (PLift (∀ (ea eb : Env) (xs : List Word), pa.map ea = pb.map eb →
      Each.scan (a.stepBy ka resultA) ea xs = Each.scan (b.stepBy kb resultB) eb xs)) := do
  guard (pa.length ≤ 64 ∧ pa.length = pb.length)
  let _ ← (checkReads a (ka :: pa) resultA).run 2048
  let _ ← (checkReads b (kb :: pb) resultB).run 2048
  let (law,_) ← (compare a b ka kb pa pb
    (resultA :: pa.map Expr.var) (resultB :: pb.map Expr.var)).run 16384
  return ⟨by
    intro ea eb xs
    induction xs generalizing ea eb with
    | nil => intros; rfl
    | cons x xs ih =>
      intro agree
      have one := law.down ea eb x agree
      simp only [List.map_cons, List.cons.injEq, List.map_map] at one
      simp only [Each.scan, stepBy, one.1]
      exact congrArg (List.cons _) (ih _ _ one.2)⟩

end Lorenz.Loan.Edit
