import Lorenz.ScalarTerm

/-! Count scalar occurrences against a shared checker budget. An expression
may be a compact graph with a very large expansion. -/
namespace Lorenz.Scalar

mutual
def Expr.visitTree (e : Expr) : Check Unit := do
  visit
  match e with
  | .lit _ | .var _ => pure ()
  | .unary _ x => Expr.visitTree x
  | .bin _ x y => Expr.visitTree x; Expr.visitTree y
  | .select c x y => Expr.visitTree c; Expr.visitTree x; Expr.visitTree y
  | .call _ args => Args.visitTrees args

def Args.visitTrees : Args → Check Unit
  | .nil => pure ()
  | .cons x xs => do Expr.visitTree x; Args.visitTrees xs
end

end Lorenz.Scalar
