/-! Single-stage storage choices shared by command parsing and the module reader. -/
namespace Lorenz.Plugin

inductive Packing where
  | words
  | bytes
  | byteInput
  deriving DecidableEq, Repr

def Packing.flag : Packing → Option String
  | .words => none
  | .bytes => some "--packed"
  | .byteInput => some "--byte-input"

end Lorenz.Plugin
