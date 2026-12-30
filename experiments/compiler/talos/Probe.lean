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

private def csv (xs : List Nat) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)

private def measurePlugin (m : Wasm.Module) (readers limit : Nat) (row : String) : IO Unit := do
  let [input,params,reply] := row.splitOn "|" | throw <| IO.userError "malformed test"
  let sources ← (input.splitOn ";").mapM numbers
  let args ← numbers params
  let ack ← u32 reply
  let [f] := m.funcs | throw <| IO.userError "expected one function"
  unless sources.length == readers && f.params.length == args.length && args.length ≥ readers + 4 do
    throw <| IO.userError "wrong arity"
  let s : Store Log := m.initialStore
  let base := 4 * readers * limit
  unless base ≤ s.mem.pages * 65536 && sources.all (·.length ≤ limit) do
    throw <| IO.userError "input too large"
  -- A short prefix may leave earlier words in the same reader region.
  -- A denied call receives its real lengths but can have no staged data.
  let xs := (sources.map List.toArray).toArray
  let mem := { s.mem with bytes := fun i =>
    let words := xs[i/4/limit]?.getD #[]
    ((words[i/4%limit]?.getD 0) >>> (8 * (i%4)).toUInt32).toUInt8 }
  let host : HostEnv Log := { funcs := [publisher ack] }
  let start ← match initSingleModuleConfig m host 1 { s with mem } (args.reverse.map Value.i32) with
    | .ok c => pure c
    | .error err => throw <| IO.userError err.message
  let mut c := start
  let mut operands := 0
  let mut labels := 0
  let mut exits := 0
  let mut tees : List Nat := []
  let mut reads : List Nat := []
  let mut writes : List Nat := []
  let mut scratch : Array UInt32 := #[]
  let mut slots : List Nat := []
  -- Independent safety stop. Include transitions for exiting control labels.
  for steps in [:310001] do
    match c.expr with
    | .running t =>
      operands := max operands t.locals.values.length
      labels := max labels t.control.length
      let one := runSteps 1 c
      let [kind] := one.trace | throw <| IO.userError "missing step"
      let some next := one.result.finalConfig? | throw <| IO.userError "internal error"
      match kind with
      | .instruction (.localTee slot) =>
        let .i32 v :: _ := t.locals.values | throw <| IO.userError "expected i32 selector"
        let .running after := next.expr | throw <| IO.userError "local.tee did not advance"
        let some (.i32 saved) := after.locals.get slot | throw <| IO.userError "missing selector"
        let .i32 kept :: _ := after.locals.values | throw <| IO.userError "empty operand stack"
        unless v == kept && v == saved do throw <| IO.userError "incorrect local.tee"
        tees := v.toNat :: slot :: tees
      | .instruction (.load32 off) =>
        let .i32 a :: _ := t.locals.values | throw <| IO.userError "load without address"
        reads := (a.toNat + off.toNat) :: reads
      | .instruction (.store32 off) =>
        let .i32 v :: .i32 a :: _ := t.locals.values | throw <| IO.userError "bad store"
        let address := a.toNat + off.toNat
        let i := (address - base) / 4
        unless address ≥ base && address % 4 == 0 && i ≤ scratch.size do
          throw <| IO.userError "write outside scratch prefix"
        scratch := if i == scratch.size then scratch.push v else scratch.set! i v
        writes := v.toNat :: address :: writes
      | .instruction _ => pure ()
      | .administrative .exitControl => exits := exits + 1
      | .administrative .returnFromFunction =>
        let .ret :: _ := t.code | throw <| IO.userError "expected explicit return"
        slots ← (t.locals.params ++ t.locals.locals).mapM fun
          | .i32 x => pure x.toNat
          | _ => throw <| IO.userError "expected i32 local"
      | .host 0 =>
        let .call 0 :: _ := t.code | throw <| IO.userError "expected direct call"
      | _ => throw <| IO.userError "unexpected transition"
      c := next
    | .done [.i32 v] =>
      let out := match c.store.wasm.host with
        | none => "-"
        | some (off, values) => toString off ++ "|" ++ csv (values.map UInt32.toNat)
      let final := c.store.wasm.mem
      for (words,r) in sources.zipIdx do
        for (word,i) in words.zipIdx do
          unless final.read32 (4*(r*limit+i)).toUInt32 == word do
            throw <| IO.userError "changed input"
      for (word,i) in scratch.toList.zipIdx do
        unless final.read32 (base + 4*i).toUInt32 == word do throw <| IO.userError "changed scratch"
      let counts := s!"{v} {steps - exits} {operands} {labels} {final.pages}"
      let accesses := s!"{csv reads.reverse} {csv writes.reverse} {csv tees.reverse}"
      IO.println s!"{counts} {accesses} {csv slots} {out}"
      return
    | .trapped reason =>
      throw <| IO.userError s!"unexpected trap {reason.message}"
    | _ => throw <| IO.userError "expected one i32"
  throw <| IO.userError "probe step cap exhausted"

def main (argv : List String) : IO Unit := do
  let [file, tests, count, stride] := argv | throw <| IO.userError "expected WAT, inputs, readers and limit"
  let readers := (← u32 count).toNat
  let limit := (← u32 stride).toNat
  let entry := if readers == 1 then "run" else s!"run{readers}"
  let m ← match Wasm.Decoder.Wat.decodeForVerification (← IO.FS.readFile file) with
    | .ok m => pure m
    | .error err => throw <| IO.userError err
  let some decl := m.memory | throw <| IO.userError "expected memory"
  let imp : ImportDecl := ⟨"lorenz", "publish", [.i32, .i32], [.i32]⟩
  unless m.imports == [imp] && readers > 0 && m.findExport entry == some 1 &&
    m.memoryExports == [("memory", 0)] && decl.data.isEmpty && !decl.is64 &&
    m.startFunc.isNone && m.importedMemories.isEmpty && m.memoriesWithinLimit &&
    m.globals.isEmpty && m.tables.isEmpty && m.elements.isEmpty &&
    m.tags.isEmpty && m.extraMemories.isEmpty do
    throw <| IO.userError "unsupported module profile"
  for row in (← IO.FS.readFile tests).splitOn "\n" do
    unless row.isEmpty do measurePlugin m readers limit row
