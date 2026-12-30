import Lorenz.ScalarExpr

/-!
# A decision tree for an owner call

The caller retains the input words. A successful leaf supplies metadata
and the new words, described by a sequence of repeated values.
-/
namespace Lorenz.Owner
open Scalar

inductive Script where
  | bind (key : String) (e : Expr) (next : Script)
  | branch (test : Expr) (yes no : Script)
  | reply (header : List Expr) (suffix : List (Expr × Expr))
  | deny

def Script.eval : Script → Env → Option (List Word)
  | .bind key e next, env => next.eval (put env key (e.eval env))
  | .branch test yes no, env =>
    if test.eval env != 0 then yes.eval env else no.eval env
  | .reply header suffix, env =>
    some (header.map (fun e => e.eval env) ++ suffix.flatMap
      (fun (n,x) => List.replicate (n.eval env).toNat (x.eval env)))
  | .deny, _ => none

end Lorenz.Owner
