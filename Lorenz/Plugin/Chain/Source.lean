import Lorenz.Plugin.Pipeline.Source
import Lorenz.Plugin.Pipeline.Two

/-! A two-stage view for proofs that name the decoder and consumer
separately. The parser and the sizing proof are shared by every length. -/
namespace Lorenz.Plugin.Chain

def parse (root : Modules.Project) : Except String Chain :=
  match h : Pipeline.parse root with
  | .error why => .error why
  | .ok (.more a (.last b)) =>
    if plain : a.wordIndex = none ∧ b.wordIndex = none then
      if direct : a.transfer = none ∧ b.transfer = none then
        .ok ⟨a,b,Pipeline.parse_sized h,plain.1,plain.2,direct⟩
      else .error (root.site.report root.tail "use Pipeline for a metered handoff")
    else .error (root.site.report root.tail "use Pipeline for an argument-dependent width")
  | .ok _ => .error (root.site.report root.tail "expected a two-stage plugin")

end Lorenz.Plugin.Chain
