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

private def snapshot (locals : Locals) : IO String := do
  let values ← (locals.params ++ locals.locals).mapM fun
    | .i32 x => pure x.toNat
    | _ => throw <| IO.userError "expected i32 local"
  return csv values

private def put (words : Array UInt32) (base stop addr : Nat) (v : UInt32) : IO (Array UInt32) := do
  let i := (addr - base) / 4
  unless addr ≥ base && addr + 4 ≤ stop && addr % 4 == 0 && i ≤ words.size do
    throw <| IO.userError "write outside scratch prefix"
  return if i == words.size then words.push v else words.set! i v

-- The first pass either publishes its count or returns it to the wrapper.
private def counter : Program → Option Nat
  | .localGet i :: .call 0 :: _ | [.localGet i] => some i
  | _ :: rest => counter rest
  | [] => none

private def bounds (locals : Locals) (slot high : Nat) : IO (Nat × Nat) := do
  let some (.i32 n) := locals.get slot | throw <| IO.userError "missing output count"
  let some (.i32 k) := locals.get (slot+1) | throw <| IO.userError "missing checkpoint"
  unless k ≤ n && n.toNat ≤ high do throw <| IO.userError "unwritten output prefix"
  return (k.toNat, n.toNat)

private def measurePlugin (m : Wasm.Module) (readers limit output : Nat) (seed : Array UInt32)
    (row : String) : IO Unit := do
  let [input,params,reply] := row.splitOn "|" | throw <| IO.userError "malformed test"
  let sources ← (input.splitOn ";").mapM numbers
  let args ← numbers params
  let ack ← u32 reply
  let f :: _ := m.funcs | throw <| IO.userError "missing entry"
  let chain := m.funcs.length == 3
  unless sources.length == readers && f.params.length == args.length && args.length ≥ readers + 4 do
    throw <| IO.userError "wrong arity"
  let s : Store Log := m.initialStore
  let base := 4 * readers * limit
  let stop := s.mem.pages * 65536
  unless base ≤ output && output ≤ stop && sources.all (·.length ≤ limit) do
    throw <| IO.userError "input too large"
  let slot ← if seed.isEmpty then pure none else do
    let some owner := m.funcs[chain.toNat]? | throw <| IO.userError "missing first pass"
    let some i := counter owner.body | throw <| IO.userError "missing output count"
    let regionEnd := if chain then output else stop
    unless base + 4*seed.size ≤ regionEnd do throw <| IO.userError "invalid scratch seed"
    pure (some i)
  -- A short prefix may leave earlier words in the same reader region.
  -- A denied call receives its real lengths but can have no staged data.
  let xs := (sources.map List.toArray).toArray
  let mem := { s.mem with bytes := fun i =>
    let words := xs[i/4/limit]?.getD #[]
    let word := if i ≥ base then seed[(i-base)/4]? else words[i/4%limit]?
    ((word.getD 0) >>> (8 * (i%4)).toUInt32).toUInt8 }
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
  let mut intermediate : Array UInt32 := #[]
  let mut scratch : Array UInt32 := #[]  -- seeding never authorizes reads
  let mut pending : Option Nat := none
  let mut frames : List String := []
  let mut handoff := "-"
  let mut retained := 0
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
      | .instruction (.call i) =>
        let .running callee := next.expr | throw <| IO.userError "missing callee"
        unless chain && t.calls.isEmpty && t.control.isEmpty && callee.calls.length == 1 &&
            i == frames.length + 2 && i ≤ 3 && t.locals.values.reverse == callee.locals.params do
          throw <| IO.userError "unexpected private call"
      | .instruction (.localTee slot) =>
        let .i32 v :: _ := t.locals.values | throw <| IO.userError "expected i32 selector"
        let .running after := next.expr | throw <| IO.userError "local.tee did not advance"
        let some (.i32 saved) := after.locals.get slot | throw <| IO.userError "missing selector"
        let .i32 kept :: _ := after.locals.values | throw <| IO.userError "empty operand stack"
        unless v == kept && v == saved do throw <| IO.userError "incorrect local.tee"
        tees := v.toNat :: slot :: tees
      | .instruction (.load32 off) =>
        if chain && t.calls.isEmpty then throw <| IO.userError "wrapper load"
        let .i32 a :: _ := t.locals.values | throw <| IO.userError "load without address"
        let address := a.toNat + off.toNat
        if pending.isSome then throw <| IO.userError "load before write-back"
        if address ≥ base && !frames.isEmpty then
          unless address % 4 == 0 && address + 4 ≤ base + 4*retained do
            throw <| IO.userError "consumer read outside retained prefix"
        else if address ≥ base then
          let some i := slot | throw <| IO.userError "unexpected scratch load"
          let words := if chain then intermediate else scratch
          let (mark, count) ← bounds t.locals i words.size
          let k := a.toNat / 4
          unless off.toNat == base && a.toNat % 4 == 0 && mark ≤ k && k < count do
            throw <| IO.userError "load outside pending interval"
          let .running after := next.expr | throw <| IO.userError "missing loaded word"
          let .i32 v :: _ := after.locals.values | throw <| IO.userError "empty load result"
          unless words[k]? == some v do throw <| IO.userError "stale scratch word"
          pending := some address
        reads := address :: reads
      | .instruction (.store32 off) =>
        let .i32 v :: .i32 a :: _ := t.locals.values | throw <| IO.userError "bad store"
        let address := a.toNat + off.toNat
        if chain && t.calls.isEmpty then throw <| IO.userError "wrapper store"
        if frames.isEmpty then
          if let some i := slot then
            let high := if chain then intermediate.size else scratch.size
            let (mark, count) ← bounds t.locals i high
            let k := (address - base) / 4
            match pending with
            | some saved =>
              unless saved == address && mark ≤ k && k < count do
                throw <| IO.userError "invalid write-back"
              pending := none
            | none =>
              unless address == base + 4*count do throw <| IO.userError "invalid append"
        if chain && frames.isEmpty then
          intermediate ← put intermediate base output address v
        else
          scratch ← put scratch output stop address v
        writes := v.toNat :: address :: writes
      | .instruction _ => pure ()
      | .administrative .exitControl => exits := exits + 1
      | .administrative .returnFromCall =>
        let .running caller := next.expr | throw <| IO.userError "missing caller"
        unless chain && caller.calls.isEmpty && t.locals.values == caller.locals.values do
          throw <| IO.userError "private call lost its results"
        if frames.isEmpty then
          -- Head is the top of the stack. Both returned words must survive
          -- the interpreter's own resumption of the wrapper.
          let [.i32 n, .i32 flag] := caller.locals.values | throw <| IO.userError "missing pair"
          unless t.code.isEmpty && pending.isNone && n.toNat ≤ intermediate.size do
            throw <| IO.userError "unexpected intermediate"
          retained := n.toNat
          handoff := csv [flag.toNat, retained]
          exits := exits + 1  -- implicit end of producer
        else
          let .ret :: _ := t.code | throw <| IO.userError "expected consumer return"
        frames := (← snapshot t.locals) :: frames
      | .administrative .finish =>
        unless chain && frames.length == 2 do throw <| IO.userError "unexpected implicit end"
        exits := exits + 1  -- implicit end of wrapper
        frames := (← snapshot t.locals) :: frames.reverse
      | .administrative .returnFromFunction =>
        let .ret :: _ := t.code | throw <| IO.userError "expected explicit return"
        frames := (← snapshot t.locals) :: frames.reverse
      | .host 0 =>
        let .call 0 :: _ := t.code | throw <| IO.userError "expected direct call"
        if chain && (t.calls.length != 1 || frames.length != 1) then
          throw <| IO.userError "only the consumer can publish"
      | _ => throw <| IO.userError "unexpected transition"
      c := next
    | .done [.i32 v] =>
      let out := match c.store.wasm.host with
        | none => "-"
        | some (off, values) => toString off ++ "|" ++ csv (values.map UInt32.toNat)
      if pending.isSome then throw <| IO.userError "missing write-back"
      let final := c.store.wasm.mem
      let written := if chain then intermediate.size else scratch.size
      for i in [written:seed.size] do
        unless final.read32 (base + 4*i).toUInt32 == seed[i]! do
          throw <| IO.userError "changed scratch suffix"
      for (words,r) in sources.zipIdx do
        for (word,i) in words.zipIdx do
          unless final.read32 (4*(r*limit+i)).toUInt32 == word do
            throw <| IO.userError "changed input"
      for (startAt,words) in [(base,intermediate), (output,scratch)] do
        for (word,i) in words.toList.zipIdx do
          unless final.read32 (startAt + 4*i).toUInt32 == word do
            throw <| IO.userError "changed scratch"
      let counts := s!"{v} {steps - exits} {operands} {labels} {final.pages}"
      let accesses := s!"{csv reads.reverse} {csv writes.reverse} {csv tees.reverse}"
      IO.println s!"{counts} {accesses} {String.intercalate ";" frames} {handoff} {out}"
      return
    | .trapped reason =>
      throw <| IO.userError s!"unexpected trap {reason.message}"
    | _ => throw <| IO.userError "expected one i32"
  throw <| IO.userError "probe step cap exhausted"

def main (argv : List String) : IO Unit := do
  let file :: tests :: count :: stride :: extra := argv
    | throw <| IO.userError "expected WAT, inputs, readers and limit"
  let seed ← match extra with
    | [] => pure #[]
    | [xs] => (·.toArray) <$> numbers xs
    | _ => throw <| IO.userError "expected one scratch seed"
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
    m.importedGlobals.isEmpty && m.tables.isEmpty && m.elements.isEmpty &&
    m.tags.isEmpty && m.extraMemories.isEmpty do
    throw <| IO.userError "unsupported module profile"
  let base := 4 * readers * limit
  let results : List (List ValueType) := m.funcs.map (·.results)
  let output ← match results, m.globals, m.globalExports with
    | [[.i32]], [], [] => pure base
    | [[.i32], [.i32,.i32], [.i32]], [g], [("scratch",0)] => do
      let .i32 off := g.init | throw <| IO.userError "expected i32 scratch"
      unless !g.isMut && g.initExpr.isEmpty && off.toNat % 4 == 0 && base + 4*limit ≤ off.toNat do
        throw <| IO.userError "invalid chain scratch"
      pure off.toNat
    | _, _, _ => throw <| IO.userError "unexpected functions or globals"
  for row in (← IO.FS.readFile tests).splitOn "\n" do
    unless row.isEmpty do measurePlugin m readers limit output seed row
