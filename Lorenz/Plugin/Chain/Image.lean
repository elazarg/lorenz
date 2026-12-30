import Lorenz.Plugin.Chain.Entry
import Lorenz.Plugin.Plan

/-!
# The entry wrapper and its two private functions

The wrapper uses one temporary for the intermediate length and one
for the longest external input when required. Helper calls are
sequential. Each receives the ordinary reader lengths, grant words and
its own word arguments. The producer returns a flag and length. Only
the consumer can invoke the host.
-/
namespace Lorenz.Plugin.Chain

structure Image where
  gate : Plan
  first : Plan
  last : Plan
  deriving Repr, DecidableEq

namespace Image

variable (m : Image)

def middle := m.gate.arity
def prefixArgs := m.first.arity - (4 + m.first.readers)

/-- Wrapper local numbers in order for the first call. -/
def firstArgs : List Nat :=
  List.range (4 + m.first.readers) ++ List.range' (4 + m.gate.readers) m.prefixArgs

/-- The last call receives the actual intermediate length in local zero. -/
def lastArgs : List Nat :=
  [m.middle,1,2,3,4] ++
    List.range' (4 + m.first.readers) (m.last.readers - 1) ++
    List.range' (4 + m.gate.readers + m.prefixArgs) (m.last.arity - (4 + m.last.readers))

end Image
end Lorenz.Plugin.Chain
