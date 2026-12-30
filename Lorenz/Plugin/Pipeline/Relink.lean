import Lorenz.Plugin.Relink
import Lorenz.Plugin.Pipeline.Source

/-! Rechecking the unchanged client against a new provider also checks
every effective stage price after any client budgets and predicates. -/
namespace Lorenz.Plugin.Pipeline

structure Change {files provider key} (s : Named.Rebuilt files provider key) where
  before : Pipeline
  after : Pipeline
  original : parse s.client = .ok before
  replacement : parse s.candidate = .ok after
  compatible : after.covers before = true

variable {files provider key} {s : Named.Rebuilt files provider key}

def relink (s : Named.Rebuilt files provider key) : Except String (Change s) :=
  match a : parse s.client, b : parse s.candidate with
  | .error msg, _ => .error msg
  | _, .error msg => .error s!"relinked client: {msg}"
  | .ok old, .ok new =>
    if ok : new.covers old then .ok ⟨old,new,a,b,ok⟩
    else .error "relinked plugin does not preserve all stage signatures, handoff caps and resource ceilings"

theorem Change.admission (c : Change s) (ns : List Nat) (args : List Scalar.Word) (b : Budget) :
    c.before.admitted ns args b = true → c.after.admitted ns args b = true :=
  (covers_sound c.compatible).2.2 ns args b

theorem Change.identical (c : Change s) (reverse : c.before.covers c.after = true)
    (ns : List Nat) (args : List Scalar.Word) (b : Budget) :
    c.before.admitted ns args b = c.after.admitted ns args b :=
  same_gates reverse c.compatible ns args b

end Lorenz.Plugin.Pipeline
