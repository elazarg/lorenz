/-! The ordered publication imports of a plugin. -/
namespace Lorenz.Plugin

structure Ports where
  first : String := "publish"
  rest : List String := []
  deriving DecidableEq, Repr

namespace Ports

def names (p : Ports) := p.first :: p.rest
def count (p : Ports) := p.rest.length + 1

/-- Each fallback adds a quota split and a possible host call. -/
def reserve (p : Ports) := 2 * p.rest.length

/-- Each fallback extends the successful guest path by at most eight operations. -/
def overhead (p : Ports) := 8 * p.rest.length

end Ports
end Lorenz.Plugin
