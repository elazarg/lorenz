import Lorenz.Plugin.Encoding
import Lorenz.Plugin.Plan

/-!
# Storage width of a single-pass WebAssembly plugin

Plan offsets and lengths count elements. Packing changes their physical
representation in linear memory. Scalar parameters and locals stay i32.
-/
namespace Lorenz.Plugin

inductive Element where
  | word
  | byte
  deriving DecidableEq, Repr

def Element.offset (x : Element) (i : Nat) : Nat :=
  match x with
  | .word => 4 * i
  | .byte => i

namespace Packing

def input : Packing → Element
  | .words => .word
  | .bytes | .byteInput => .byte

def output : Packing → Element
  | .words | .byteInput => .word
  | .bytes => .byte

/-- Byte address of the first output element. Padding belongs to neither region. -/
def scratch (k : Packing) (p : Plan) : Nat :=
  match k with
  | .words => 4 * p.scratch
  | .bytes => p.scratch
  | .byteInput => ((p.scratch + 3) / 4) * 4

/-- A mixed layout needs the unrounded element counts of both regions. -/
def pages (k : Packing) (p : Plan) : Nat :=
  match k with
  | .words => p.pages
  | .bytes => (p.pages + 3) / 4
  | .byteInput => max 1 ((k.scratch p + 4 * p.capacity + 65535) / 65536)

/-- Reader offsets are measured from the start of linear memory. -/
def offset (k : Packing) (n : Nat) : Nat := k.input.offset n

def exportName (k : Packing) (p : Plan) : String :=
  match k with
  | .words => p.exportName
  | .bytes => if p.readers ≤ 1 then "runBytes" else s!"runBytes{p.readers}"
  | .byteInput => if p.readers ≤ 1 then "runByteIn" else s!"runByteIn{p.readers}"

end Packing
end Lorenz.Plugin
