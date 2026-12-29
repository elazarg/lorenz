import Lorenz.Wasm.WordCheck
import Lorenz.ScalarExact
import Lorenz.ScalarParse

/-!
# Recover public formulas from successful optimizations

Reconstruct a scalar expression, render it in source syntax, parse it
again and use the same public proof as an ordinary declaration. The
source proof may use less information than a linked validation. No
proposal changes a public signature until an author adopts it.
-/
namespace Lorenz.Wasm.Kernel

private def parseFormula (params : List String) (text : String) : Option Term := do
  let ts ← (Scalar.lex text).toOption
  let (e,[]) ← ((Scalar.Parse.expression [] params).run ts).toOption | none
  e.promise params

structure Suggestion (h : Scalar.Helper) where
  text : String
  formula : Term
  parsed : parseFormula h.params text = some formula
  exact : ∀ xs, (h.run xs).1 = formula.eval (Scalar.values xs)

variable {h : Scalar.Helper}

theorem Suggestion.bounded (s : Suggestion h) (xs : List Scalar.Word) :
    (h.run xs).1.toNat ≤ upper s.formula := by
  rw [s.exact]
  exact upper_ok _ _

def Suggestion.clauses (s : Suggestion h) : String :=
  let eq := "ensures result == " ++ s.text
  let n := upper s.formula
  if n < h.upper then eq ++ s!"\nensures result <= {n}" else eq

/-- Even a correct linked result may depend on unpublished callee bodies.
Recheck the rendered expression before offering it for an interface. -/
def suggest (h : Scalar.Helper) (t : Term) : Except String (Suggestion h) := do
  let u := (simplify t).canonical
  if u.nodes > 1024 then throw "recovered formula exceeds 1024 source nodes"
  let text := u.render (fun i => h.params[i]?.getD "")
  if parsed : parseFormula h.params text = some u then
    let proof ← (h.proveFormula u).mapError (fun e =>
      "no suggestion justified by public callee promises: " ++ e)
    return ⟨text,u,parsed,proof.property⟩
  throw "recovered formula cannot be expressed within the source limits"

def fromModule {bytes : ByteArray} (c : Certificate (spec h) bytes) :
    Except String (Suggestion h) := do
  let m := c.target
  let some block := Block.read m.arity m.body true
    | throw "cannot reconstruct this module as a word formula"
  let some t := block.val.project m.arity
    | throw "recovered formula exceeds the projection budget"
  suggest h t.val

end Lorenz.Wasm.Kernel
