import Lorenz.Plugin.Source
import Lorenz.SourceClaims

/-!
# Check an import substitution once for either kind of client

Preserve the same registry and token evidence when checking a closed
claim or an open, input-dependent admission gate.
-/
namespace Lorenz
namespace Named

/-- Compare the effective gates and offers at the unchanged client.
Each installation mode also supplies its own registry evidence. -/
structure Clients where
  client : Modules.Project
  candidate : Modules.Project
  same : client.tail = candidate.tail

structure Rebuilt (files provider : List Modules.SourceFile) (key : System.FilePath)
    extends Clients where
  checked : ∃ entry imports plan impl spec rest,
    Modules.registry files = .ok ((entry,client) :: imports) ∧
    imports.lookup key = some spec ∧
    Modules.rewire files provider key = .ok plan ∧
    Modules.registry plan.sources = .ok ((entry,candidate) :: rest) ∧
    rest.lookup plan.target = some impl ∧ Compatible impl spec

theorem Rebuilt.pool {files provider key} (s : Rebuilt files provider key)
    (p : Parsed s.client) (q : Parsed s.candidate) (old : p.Honors) (new : q.Honors) :
    Relinked files provider key := by
  obtain ⟨entry,imports,plan,impl,spec,rest,orig,found,swap,rebuilt,supplied,ok⟩ := s.checked
  exact ⟨entry,s.client,imports,plan,impl,spec,s.candidate,rest,orig,found,swap,
    rebuilt,supplied,ok,s.same,p,q,p.relink_sound q s.same old new⟩

end Named

namespace Plugin

structure Change {files provider key} (s : Named.Rebuilt files provider key) where
  before : Entry
  after : Entry
  original : parse s.client = .ok before
  replacement : parse s.candidate = .ok after
  compatible : after.covers before = true

variable {files provider key} {s : Named.Rebuilt files provider key}

def change (s : Named.Rebuilt files provider key) : Except String (Change s) :=
  match a : parse s.client, b : parse s.candidate with
  | .error msg, _ => .error msg
  | _, .error msg => .error s!"relinked client: {msg}"
  | .ok old, .ok new =>
    if ok : new.covers old then .ok ⟨old,new,a,b,ok⟩
    else .error "relinked plugin does not preserve the input interface and resource ceilings"

theorem Change.admission (c : Change s) (ns : List Nat) (b : Budget) :
    c.before.admitted ns b = true → c.after.admitted ns b = true :=
  (Entry.covers_sound c.compatible).2.2 ns b

theorem Change.identical (c : Change s) (reverse : c.before.covers c.after = true)
    (ns : List Nat) (b : Budget) : c.before.admitted ns b = c.after.admitted ns b :=
  Entry.same_gates reverse c.compatible ns b

end Plugin
end Lorenz
