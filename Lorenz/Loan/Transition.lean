import Lorenz.Loan.Pass
import Lorenz.ScalarExact

/-!
# Comparing stateful array visits

Pull a list of observations back through each edit and compare them
using corresponding input slots. For a stateful scan the observations
are the emitted word and all carried registers. Their equality gives an
invariant for every suffix of the array.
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

private def checkReads (e : Edit) (keys : List String) (outs : List Expr) : Check Unit := do
  let bound ← bindings keys e
  outs.forM (reads bound)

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

/-- Project only known input names. A missing register cannot be treated
as zero since the initial environments are arbitrary. -/
private def project (params : List String) (t : Term String) :
    Check {u : Term Nat // ∀ env, t.eval env = u.eval (values (params.map env))} :=
  match t with
  | .lit v => pure ⟨.lit v, fun _ => rfl⟩
  | .var name =>
    match slot : params.idxOf? name with
    | none => failure
    | some i => pure ⟨.var i, by
      intro env
      obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp slot
      simp [Term.eval, values, List.getElem?_eq_getElem lt, eq]⟩
  | .unary op a => do
    let ⟨u,hu⟩ ← project params a
    return ⟨.unary op u, fun env => congrArg op.eval (hu env)⟩
  | .bin op a b => do
    let ⟨u,hu⟩ ← project params a
    let ⟨v,hv⟩ ← project params b
    return ⟨.bin op u v, fun env => congr (congrArg op.eval (hu env)) (hv env)⟩
  | .select c a b => do
    let ⟨w,hw⟩ ← project params c
    let ⟨u,hu⟩ ← project params a
    let ⟨v,hv⟩ ← project params b
    return ⟨.select w u v, by intro env; simp only [Term.eval, hw, hu, hv]⟩

private def observe (e : Edit) (params : List String) (out : Expr) :
    Check {u : Term Nat // ∀ env,
      out.eval (e.apply env) = u.eval (values (params.map env))} := do
  let ⟨source,eq⟩ ← out.symbol .linked
  source.check .linked
  let ⟨.value t,h⟩ ← before e (.value source) | failure
  t.check
  let ⟨u,hu⟩ ← project params t
  return ⟨u, fun env => (eq _).trans ((h env).symm.trans (hu env))⟩

private def compare (a b : Edit) (pa pb : List String) :
    (ra rb : List Expr) → Check (PLift (∀ (ea eb : Env),
      pa.map ea = pb.map eb →
      ra.map (·.eval (a.apply ea)) = rb.map (·.eval (b.apply eb))))
  | [], [] => pure ⟨fun _ _ _ => rfl⟩
  | i :: is, j :: js => do
    let ⟨u,hu⟩ ← observe a pa i
    let ⟨v,hv⟩ ← observe b pb j
    if ok : u.equivalent v then
      let ⟨ih⟩ ← compare a b pa pb is js
      return ⟨by
        intro ea eb agree
        rw [List.map_cons, List.map_cons, hu, hv, agree, Term.equivalent_sound ok,
          ih ea eb agree]⟩
    else failure
  | _, _ => failure

-- Check equal arity and the limit before mapping either list.
private def paired : Nat → List α → List α → Bool
  | _, [], [] => true
  | n+1, _ :: xs, _ :: ys => paired n xs ys
  | _, _, _ => false

/-- Compare observations of two edits under corresponding register names.
Inputs can include the current word alongside 64 registers. Outputs
can include an optional word (presence and value) alongside those
registers. Each side gets 2048 credits for syntax and helper terms. One symbolic budget covers
all outputs, with the scalar contract size limit on each term entering
the solver. Failure is inconclusive. -/
def sameOutputs? (a b : Edit) (pa pb : List String) (oa ob : List Expr) :
    Option (PLift (∀ (ea eb : Env), pa.map ea = pb.map eb →
      oa.map (·.eval (a.apply ea)) = ob.map (·.eval (b.apply eb)))) := do
  guard (paired 65 pa pb && paired 66 oa ob)
  let _ ← (checkReads a pa oa).run 2048
  let _ ← (checkReads b pb ob).run 2048
  let (law,_) ← (compare a b pa pb oa ob).run 16384
  return law

private theorem put_map (env : Env) (key : String) (x : Word) (ps : List String) :
    ps.map (put env key x) = List.zipWith (fun (hit : Bool) v => if hit then x else v)
      (ps.map (· == key)) (ps.map env) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.zipWith, ih]
    simp [put]

/-- Compare a single visit and lift the result to every input length.
The current item occupies the first slot. If the binder also occurs in
the carried registers, both visits must overwrite corresponding slots. -/
def sameBy? (a b : Edit) (ka kb : String) (resultA resultB : Expr) (pa pb : List String) :
    Option (PLift (∀ (ea eb : Env) (xs : List Word), pa.map ea = pb.map eb →
      Each.scan (a.stepBy ka resultA) ea xs = Each.scan (b.stepBy kb resultB) eb xs)) := do
  guard (paired 64 pa pb)
  if aligned : pa.map (· == ka) = pb.map (· == kb) then
    let law ← sameOutputs? a b (ka :: pa) (kb :: pb)
      (resultA :: pa.map Expr.var) (resultB :: pb.map Expr.var)
    return ⟨by
      intro ea eb xs
      induction xs generalizing ea eb with
      | nil => intros; rfl
      | cons x xs ih =>
        intro agree
        have input : (ka :: pa).map (put ea ka x) = (kb :: pb).map (put eb kb x) := by
          rw [put_map, put_map]
          simp [aligned, agree]
        have one := law.down _ _ input
        simp only [List.map_cons, List.cons.injEq, List.map_map] at one
        simp only [Each.scan, stepBy, one.1]
        exact congrArg (List.cons _) (ih _ _ one.2)⟩
  else none

end Lorenz.Loan.Edit
