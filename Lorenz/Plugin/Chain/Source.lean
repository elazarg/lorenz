import Lorenz.Plugin.Pipeline.Source
import Lorenz.Plugin.Pipeline.Two

/-! A two-stage view for proofs that name the decoder and consumer
separately. The parser and the sizing proof are shared by every length. -/
namespace Lorenz.Plugin.Chain

abbrev pipeline (c : Chain) : Pipeline := .more c.first (.last c.last)

def parse (root : Modules.Project) : Except String Chain :=
  match h : Pipeline.parse root with
  | .error why => .error why
  | .ok (.more a (.last b)) =>
    if plain : a.wordIndex = none then .ok ⟨a,b,(Pipeline.parse_sized h).1,plain⟩
    else .error (root.site.report root.tail "use Pipeline for a handoff capped by a word")
  | .ok _ => .error (root.site.report root.tail "expected a two-stage plugin")

end Lorenz.Plugin.Chain
