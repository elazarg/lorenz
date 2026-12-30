import Lorenz.Wasm.Ceiling.Decode

/- Run the same reader as the proof on each module without executing guest code. -/
def main (paths : List String) : IO Unit := do
  for path in paths do
    match Lorenz.Wasm.Ceiling.decode (← IO.FS.readBinFile path) with
    | .error e => IO.println e
    | .ok _ => IO.println "accepted"
