import Lorenz.Owner
import Lorenz.Project
import Lorenz.Evaluate
import Lorenz.CLI

/-! Independent typed oracle for owner_extend.py. The ordinary procedure
sees both actual arrays. The guest sees just the source and scalar metadata. -/
namespace ExtendOracle
open Lorenz Lorenz.Named Lorenz.Store

private def scalars : (fs : Fields) → List Word → Except String (Value fs)
  | [], [] => .ok ()
  | (_, .word)::fs, x::xs => return (x, ← scalars fs xs)
  | _, _ => .error "wrong scalar arguments"

private def inputs : (fs : Fields) → Buffer → Buffer → List Word → Except String (Value fs)
  | (_, .buffer)::(_, .buffer)::fs, dst, src, args => return (dst, src, ← scalars fs args)
  | _, _, _, _ => .error "expected two input owners"

private def outputs : (fs : Fields) → Except String (Value fs → Nat × Buffer × Buffer)
  | [(_, .buffer), (_, .buffer)] => .ok fun (dst,src,_) => (0,dst,src)
  | [(_, .sum .buffer .buffer), (_, .buffer)] => .ok fun
    | (.inl dst,src,_) => (1,dst,src)
    | (.inr dst,src,_) => (2,dst,src)
  | _ => .error "expected two returned owners"

private def owner (csv : String) (extra : Option Nat) : Except String (Buffer × Usage) := do
  let xs := (← CLI.parseArray csv).data
  match extra with
  | none => return (.ofList xs, Owner.stage xs.length)
  | some k =>
    let cap := xs.length + k
    return (⟨xs,cap,Nat.le_add_right ..⟩, Owner.hold cap)

private def request (p : Procedure) (row : List String) : Except String String := do
  let (ds, ss, row) ← match row with
    | "--resume" :: d :: s :: rest => do
      pure (some (← CLI.natural "dst spare" d), some (← CLI.natural "src spare" s), rest)
    | _ => pure (none, none, row)
  let d::s::fuel::cells::frames::words := row | throw "expected two arrays and three grants"
  let (dst,a) ← owner d ds
  let (src,b) ← owner s ss
  let x ← inputs p.params dst src (← words.mapM CLI.parseWord)
  let read ← outputs p.body.ys
  let start := a.seq b
  let budget : Budget := ⟨← CLI.natural "fuel" fuel, ← CLI.natural "cells" cells,
    ← CLI.natural "frames" frames⟩
  unless start.Fits budget do return "staging"
  let free := start.remaining budget
  match Evaluate.evaluate (.call p.body.code.code) x free.cells (.budget free.steps free.frames)
      Evaluate.allowance with
  | .error (.limit msg) => throw msg
  | .error (.denied ..) => return "denied"
  | .ok r =>
    let (tag,y,z) := read r.out.1
    unless z.data == src.data && z.cap == src.cap && y.data.take dst.data.length == dst.data do
      throw "procedure changed a retained prefix or the source allocation"
    let u := start.seq r.out.2
    unless u.cells.net == (y.cells + z.cells : Nat) && u.frames.net == 0 do
      throw "incorrect live resources"
    let suffix := (y.data.drop dst.data.length).map (·.toNat)
    let bill := [u.steps,u.cells,u.frames].flatMap fun g => [g.peak, g.remaining g.peak]
    return toString (suffix ++ [tag,y.cap] ++ bill)

end ExtendOracle

def main (args : List String) : IO Unit := do
  let [path,key] := args | throw (IO.userError "expected library and procedure")
  let files ← IO.ofExcept (← Lorenz.Modules.graph path)
  match Lorenz.Modules.elaborate files with
  | .error e => throw (IO.userError e)
  | .ok root =>
    let some p := root.procs.find? (·.key == key) | throw (IO.userError "unknown procedure")
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      IO.println (← IO.ofExcept (ExtendOracle.request p (line.trimAscii.toString.splitOn " ")))
