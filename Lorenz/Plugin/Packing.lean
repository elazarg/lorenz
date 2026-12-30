import Lorenz.Plugin.Plan

/-!
# Storage width of a single-pass WebAssembly plugin

Plan offsets and lengths count elements. Packing changes their physical
representation in linear memory. Scalar parameters and locals stay i32.
-/
namespace Lorenz.Plugin

inductive Packing where
  | words
  | bytes
  deriving DecidableEq, Repr

namespace Packing

/-- A page of bytes holds four times as many elements as a page of words. -/
def pages (k : Packing) (p : Plan) : Nat :=
  match k with
  | .words => p.pages
  | .bytes => (p.pages + 3) / 4

/-- Translate a region's element offset to its byte address. -/
def offset (k : Packing) (n : Nat) : Nat :=
  match k with
  | .words => 4 * n
  | .bytes => n

def exportName (k : Packing) (p : Plan) : String :=
  match k with
  | .words => p.exportName
  | .bytes => if p.readers ≤ 1 then "runBytes" else s!"runBytes{p.readers}"

end Packing
end Lorenz.Plugin
