import Lorenz.Plugin
import Proofs.Frames

/-! Replay actual stream providers through the plugin machine. -/
open Lorenz Lorenz.Library.Frames Lorenz.Plugin

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def casesFor (provider : Stream.Func) (rate ops depth : Nat) : IO Unit := do
  if h : provider.readers.length = 1 ∧ provider.returnsWord = true then
    let e : Entry := ⟨provider,4096,h.1,h.2⟩
    let c ← IO.ofExcept (prepare e)
    let p := c.plan
    let bytes := Emit.module p
    let cert ← IO.ofExcept (certify c bytes)
    check (cert.bill.pages == 1 && cert.bill.locals == 10) "frame layout"
    check ((read p (bytes.push 0)).isOk == false) "trailing data"
    let input := [42,0,0,7,0,1]
    let sample := p.tally input [] 59 12 1 1
    check (decide (sample = ⟨ops,3,depth⟩)) s!"path count {repr sample}"
    for (xs, payload) in [(input,some [42,0,7]), ([0,1],some []), ([],none),
        ([0,1,0,1],none), ([0,0,0,1,7],none), ([4294967295,0,1],some [4294967295])] do
      let work := rate * xs.length + 11
      let cells := 2 * xs.length
      for (a,b,f,q,reply) in [(work,cells,1,1,true),(work,cells,1,0,true),
          (work,cells,1,1,false),(work-1,cells,1,1,true),(work,cells,0,1,true),
          (work,cells-1,1,1,true)] do
        let args := allowance (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 f)
        let r := e.run xs [] args q (fun _ => reply)
        let visible := if a < work || b < cells || f == 0 || q == 0 then none else payload
        check (decide (r.sent = visible)) "incorrect call"
        let y := execute p bytes xs [] (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
          (BitVec.ofNat 32 f) (BitVec.ofNat 32 q) (fun _ => reply)
        check (decide (y = some r)) "source and decoded module disagree"
  else throw (IO.userError "invalid frame provider")

def main : IO Unit := do
  casesFor decoder.provider 8 226 6
  casesFor fast.provider 7 234 5
  IO.println "Checked plugin calls, decoded operations and source receipts"
