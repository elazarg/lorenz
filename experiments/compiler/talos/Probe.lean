import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Decoder.Wat

open Wasm Wasm.SmallStep

private abbrev Log := Option (UInt32 × List UInt32)

private def publisher (ack : UInt32) : HostFn Log where
  params := [.i32, .i32]
  results := [.i32]
  invoke st args :=
    match args with
    | [.i32 off, .i32 n] =>
      if st.host.isSome || off.toNat + 4 * n.toNat > st.mem.pages * 65536 then
        .Trap st "duplicate or invalid publish"
      else
        let words := (List.range n.toNat).map fun i => st.mem.read32 (off + (4 * i).toUInt32)
        .Return [.i32 ack] { st with host := some (off, words) }
    | _ => .Trap st "invalid signature"

private def u32 (s : String) : IO UInt32 := do
  let some n := s.toNat? | throw <| IO.userError "expected a decimal"
  unless n < 2^32 do throw <| IO.userError "u32 overflow"
  return n.toUInt32

private def numbers (s : String) : IO (List UInt32) := do
  if s == "-" then return []
  (s.splitOn ",").mapM u32

private def measurePlugin (m : Wasm.Module) (base : UInt32) (row : String) : IO Unit := do
  let [input,params,reply] := row.splitOn "|" | throw <| IO.userError "malformed test"
  let words ← numbers input
  let args ← numbers params
  let ack ← u32 reply
  let [f] := m.funcs | throw <| IO.userError "expected one function"
  unless f.params.length == args.length do throw <| IO.userError "wrong arity"
  let s : Store Log := m.initialStore
  unless 4 * words.length <= s.mem.pages * 65536 do throw <| IO.userError "input too large"
  -- The host stages the input in a fresh zero-filled memory before entry.
  let xs := words.toArray
  let mem := { s.mem with bytes := fun i =>
    ((xs[i/4]?.getD 0) >>> (8 * (i%4)).toUInt32).toUInt8 }
  let host : HostEnv Log := { funcs := [publisher ack] }
  let start ← match initSingleModuleConfig m host 1 { s with mem } (args.reverse.map Value.i32) with
    | .ok c => pure c
    | .error err => throw <| IO.userError err.message
  let mut c := start
  let mut operands := 0
  let mut labels := 0
  let mut exits := 0
  let mut loads := 0
  let mut stores := 0
  -- Independent safety stop. Include transitions for exiting control labels.
  for steps in [:310001] do
    match c.expr with
    | .running t =>
      operands := max operands t.locals.values.length
      labels := max labels t.control.length
      let one := runSteps 1 c
      let [kind] := one.trace | throw <| IO.userError "missing step"
      match kind with
      | .instruction (.load32 _) => loads := loads + 1
      | .instruction (.store32 _) => stores := stores + 1
      | .instruction _ => pure ()
      | .administrative .exitControl => exits := exits + 1
      | .administrative .returnFromFunction =>
        let .ret :: _ := t.code | throw <| IO.userError "expected explicit return"
      | .host 0 =>
        let .call 0 :: _ := t.code | throw <| IO.userError "expected direct call"
      | _ => throw <| IO.userError "unexpected transition"
      let some next := one.result.finalConfig? | throw <| IO.userError "internal error"
      c := next
    | .done [.i32 v] =>
      let out := match c.store.wasm.host with
        | none => "-"
        | some (off, values) => toString off ++ "|" ++ String.intercalate "," (values.map toString)
      let final := c.store.wasm.mem
      for (word,i) in words.zipIdx do
        unless final.read32 (4*i).toUInt32 == word do throw <| IO.userError "changed input"
      let scratch := (List.range stores).map fun i => final.read32 (base + (4*i).toUInt32)
      let data := if stores == 0 then "-" else String.intercalate "," (scratch.map toString)
      let slots := f.params.length + f.locals.length
      IO.println s!"{v} {steps - exits} {operands} {labels} {loads} {slots} {final.pages} {data} {out}"
      return
    | .trapped reason =>
      throw <| IO.userError s!"unexpected trap {reason.message}"
    | _ => throw <| IO.userError "expected one i32"
  throw <| IO.userError "probe step cap exhausted"

def main (argv : List String) : IO Unit := do
  let [file, tests, scratch] := argv | throw <| IO.userError "expected WAT, inputs and scratch base"
  let base ← u32 scratch
  let m ← match Wasm.Decoder.Wat.decodeForVerification (← IO.FS.readFile file) with
    | .ok m => pure m
    | .error err => throw <| IO.userError err
  let some decl := m.memory | throw <| IO.userError "expected memory"
  let imp : ImportDecl := ⟨"lorenz", "publish", [.i32, .i32], [.i32]⟩
  unless m.imports == [imp] && m.findExport "run" == some 1 &&
    m.memoryExports == [("memory", 0)] && decl.data.isEmpty && !decl.is64 &&
    m.startFunc.isNone && m.importedMemories.isEmpty && m.memoriesWithinLimit &&
    m.globals.isEmpty && m.tables.isEmpty && m.elements.isEmpty &&
    m.tags.isEmpty && m.extraMemories.isEmpty do
    throw <| IO.userError "unsupported module profile"
  for row in (← IO.FS.readFile tests).splitOn "\n" do
    unless row.isEmpty do measurePlugin m base row
