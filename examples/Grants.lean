import Lorenz.CLI
import Proofs.FrameDelivery
import Proofs.FrequencyOffers

/-!
Run the proved grant queries with `lake env lean --run examples/Grants.lean`.
Frame asks for delivery on every input up to a length. Frequencies asks
for admission at two exact lengths, before input validation or publication.
-/
open Lorenz Lorenz.Library

namespace Grants

private def usage := "usage: (frame MAX | frequencies EVENTS QUERIES) [--steps N | --cells N] [--frames N]"

private def solve (offers : List Budget) (depth : Nat) (flags : List String) : Except String String := do
  let (args, frames) ← match flags with
    | ["--frames", f] => pure ([], ← CLI.natural "frames" f)
    | [k, v, "--frames", f] => pure ([k, v], ← CLI.natural "frames" f)
    | ["--frames", f, k, v] => pure ([k, v], ← CLI.natural "frames" f)
    | _ => pure (flags, depth)
  let noneFound := "no feasible grant"
  match args with
  | [] =>
    let feasible := offers.filter fun q => q.frames ≤ frames
    if feasible.isEmpty then return noneFound
    return String.intercalate "\n" (feasible.map fun q => s!"steps={q.steps} cells={q.cells} frames={q.frames}")
  | ["--steps", v] =>
    let some c := Budget.leastCells offers (← CLI.natural "steps" v) frames | return noneFound
    return s!"least cells={c}"
  | ["--cells", v] =>
    let some s := Budget.leastSteps offers (← CLI.natural "cells" v) frames | return noneFound
    return s!"least steps={s}"
  | _ => throw usage

def run : List String → Except String String
  | "frame" :: n :: rest => do
    solve (FrameDelivery.offers (← CLI.natural "maximum length" n)) 2 rest
  | "frequencies" :: n :: q :: rest => do
    solve (Frequencies.offers (← CLI.natural "events" n) (← CLI.natural "queries" q)) 1 rest
  | _ => throw usage

#guard (run ["frame","3","--steps","103"]).toOption == some "least cells=14"
#guard (run ["frame","3","--steps","144"]).toOption == some "least cells=13"
#guard (run ["frame","3","--cells","13"]).toOption == some "least steps=144"
#guard (run ["frame","3","--frames","1","--cells","14"]).toOption == some "no feasible grant"
#guard (run ["frame","2047","--cells","6146","--frames","2"]).toOption == some "least steps=47115"
#guard (run ["frame","2048"]).toOption == some "no feasible grant"
#guard (run ["frequencies","8064","128","--cells","8320"]).toOption == some "least steps=9291273"
#guard (run ["frequencies","8064","128","--steps","105619"]).toOption == some "least cells=16384"
#guard (run ["frequencies","8065","128"]).toOption == some "no feasible grant"
#guard (run ["frame","3","--cells","1","--steps","2"]).toOption == none

end Grants

def main (args : List String) : IO UInt32 := do
  match Grants.run args with
  | .ok answer => IO.println answer; return 0
  | .error err => IO.eprintln err; return 1
