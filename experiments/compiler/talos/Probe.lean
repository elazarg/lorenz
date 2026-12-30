import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Decoder.Wat

open Wasm Wasm.SmallStep

private abbrev Log := Option (UInt32 × List UInt32)

private def element (mem : Mem) (width addr : Nat) : UInt32 :=
  if width == 1 then (mem.read8 addr.toUInt32).toUInt32 else mem.read32 addr.toUInt32

private def publisher (width : Nat) (ack : UInt32) : HostFn Log where
  params := [.i32, .i32]
  results := [.i32]
  invoke st args :=
    match args with
    | [.i32 off, .i32 n] =>
      if off.toNat + width * n.toNat > st.mem.pages * 65536 then
        .Trap st "invalid publish"
      else
        let words := (List.range n.toNat).map fun i => element st.mem width (off.toNat + width * i)
        let offer := some (off, words)
        if st.host.isSome && st.host != offer then .Trap st "publication changed between ports"
        else .Return [.i32 ack] { st with host := offer }
    | _ => .Trap st "invalid signature"

-- SmallStep puts the head of the result list on top of the stack.
-- The guest sees the two Wasm results (value, present) in that order.
private def queryFn (table : List (UInt32 × UInt32)) : HostFn Log where
  params := [.i32]
  results := [.i32, .i32]
  invoke st args :=
    match args with
    | [.i32 key] =>
      match table.lookup key with
      | some v => .Return [.i32 1, .i32 v] st
      | none => .Return [.i32 0, .i32 0] st
    | _ => .Trap st "invalid query signature"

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

private def put (words : Array UInt32) (width base stop addr : Nat) (v : UInt32) : IO (Array UInt32) := do
  let i := (addr - base) / width
  unless addr ≥ base && addr + width ≤ stop && addr % width == 0 && i ≤ words.size do
    throw <| IO.userError "write outside scratch prefix"
  return if i == words.size then words.push v else words.set! i v

-- Each pass either publishes its count or returns it to the wrapper.
private def counter : Program → Option Nat
  | .localGet i :: .call 0 :: _ | [.localGet i] => some i
  | _ :: rest => counter rest
  | [] => none

private def bounds (locals : Locals) (slot high : Nat) : IO (Nat × Nat) := do
  let some (.i32 n) := locals.get slot | throw <| IO.userError "missing output count"
  let some (.i32 k) := locals.get (slot+1) | throw <| IO.userError "missing checkpoint"
  unless k ≤ n && n.toNat ≤ high do throw <| IO.userError "unwritten output prefix"
  return (k.toNat, n.toNat)

private def measurePlugin (m : Wasm.Module) (caps : List Nat) (inputWidth width base upper : Nat) (seed : Array UInt32)
    (typed : Bool) (row : String) : IO Unit := do
  let [input,params,reply,data] := row.splitOn "|" | throw <| IO.userError "malformed test"
  let sources ← (input.splitOn ";").mapM numbers
  let args ← numbers params
  let replies ← numbers reply
  let table ← if data == "-" then pure [] else (data.splitOn ",").mapM fun pair => do
    let [k,v] := pair.splitOn ":" | throw <| IO.userError "invalid lookup table"
    return (← u32 k, ← u32 v)
  let imports := m.imports.length
  let ports := imports - typed.toNat
  unless replies.length == ports && replies.all (· ≤ 1) do
    throw <| IO.userError "expected one boolean per port"
  let f :: _ := m.funcs | throw <| IO.userError "missing entry"
  let helpers := m.funcs.length - 1
  let chain := helpers > 0
  let counters := (if chain then m.funcs.tail else m.funcs).map fun fn => counter fn.body
  unless sources.length == caps.length && f.params.length == args.length && args.length ≥ caps.length + 4 do
    throw <| IO.userError "wrong arity"
  let s : Store Log := m.initialStore
  let inputEnd := inputWidth * caps.sum
  let stop := s.mem.pages * 65536
  unless base + width*seed.size ≤ upper && upper ≤ stop &&
      (sources.zip caps).all (fun (xs, cap) => xs.length ≤ cap &&
        (inputWidth != 1 || xs.all (· < 256))) do
    throw <| IO.userError "input or seed too large"
  -- A short prefix may leave earlier words in the same reader region.
  -- A denied call receives its real lengths but can have no staged data.
  let regions := (caps.scanl Nat.add 0).zip (sources.map List.toArray)
  let mem := { s.mem with bytes := fun i =>
    if inputEnd ≤ i && i < base then 0xa5 else
    let word := if i ≥ base then seed[(i-base)/width]? else
      regions.findSome? fun (start, xs) =>
        if start ≤ i/inputWidth then xs[i/inputWidth-start]? else none
    let stride := if i ≥ base then width else inputWidth
    ((word.getD 0) >>> (8 * (i%stride)).toUInt32).toUInt8 }
  let host : HostEnv Log := { funcs := replies.map (publisher width) ++
    (if typed then [queryFn table] else []) }
  let start ← match initSingleModuleConfig m host imports { s with mem } (args.reverse.map Value.i32) with
    | .ok c => pure c
    | .error err => throw <| IO.userError err.message
  let mut c := start
  let mut operands := 0
  let mut labels := 0
  let mut exits := 0
  let mut tees : List Nat := []
  let mut reads : List Nat := []
  let mut writes : List Nat := []
  let mut attempts : List String := []
  let mut queries : List String := []
  let mut loadedKey : Option UInt32 := none
  let mut fill : Option (UInt32 × UInt32) := none
  -- Physical scratch can outlive a pass. Only its freshly initialized prefix
  -- is eligible for handoff, pending updates or publication.
  let mut lowWords : Array UInt32 := #[]
  let mut highWords : Array UInt32 := #[]
  let mut high := 0
  let mut pending : Option Nat := none
  let mut frames : List String := []
  let mut ends : List Nat := []
  let mut handoff : List Nat := []
  let mut retained := 0
  -- A full 16,000-word table needs a larger stop, including label exits.
  let fuel := if caps.all (· == caps.headD 0) then 310000 else 750000
  for steps in [:fuel+1] do
    match c.expr with
    | .running t =>
      operands := max operands t.locals.values.length
      labels := max labels t.control.length
      let one := runSteps 1 c
      let [kind] := one.trace | throw <| IO.userError "missing step"
      let some next := one.result.finalConfig? | throw <| IO.userError "internal error"
      let lower := frames.length % 2 == 0
      let dest := if lower then base else upper
      let prev := if lower then upper else base
      match kind with
      | .instruction (.call i) =>
        let .running callee := next.expr | throw <| IO.userError "missing callee"
        unless chain && t.calls.isEmpty && t.control.isEmpty && callee.calls.length == 1 &&
            i == imports + 1 + frames.length && i ≤ imports + helpers &&
            t.locals.values.reverse == callee.locals.params do
          throw <| IO.userError "unexpected private call"
      | .instruction (.localTee slot) =>
        let .i32 v :: _ := t.locals.values | throw <| IO.userError "expected i32 selector"
        let .running after := next.expr | throw <| IO.userError "local.tee did not advance"
        let some (.i32 saved) := after.locals.get slot | throw <| IO.userError "missing selector"
        let .i32 kept :: _ := after.locals.values | throw <| IO.userError "empty operand stack"
        unless v == kept && v == saved do throw <| IO.userError "incorrect local.tee"
        tees := v.toNat :: slot :: tees
      | .instruction (.load32 off) | .instruction (.load8U off) =>
        let narrow := match kind with | .instruction (.load8U _) => true | _ => false
        let wrapper := chain && t.calls.isEmpty
        if wrapper && !(typed && frames.length == 1 && off.toNat == base && loadedKey.isNone && fill.isNone) then
          throw <| IO.userError "unexpected wrapper load"
        let .i32 a :: _ := t.locals.values | throw <| IO.userError "load without address"
        let address := a.toNat + off.toNat
        let stride := if address < base then inputWidth else width
        unless narrow == (stride == 1) do throw <| IO.userError "wrong load width"
        if address < base && address + stride > inputEnd then throw <| IO.userError "load in padding"
        if pending.isSome then throw <| IO.userError "load before write-back"
        if address ≥ base then
          let .running after := next.expr | throw <| IO.userError "missing loaded word"
          let .i32 v :: _ := after.locals.values | throw <| IO.userError "empty load result"
          let k := a.toNat / width
          unless a.toNat % width == 0 do throw <| IO.userError "unaligned scratch load"
          if !frames.isEmpty && off.toNat == prev then
            let words := if lower then highWords else lowWords
            unless k < retained && words[k]? == some v do
              throw <| IO.userError "consumer read outside retained prefix"
            if wrapper then loadedKey := some v
          else
            let some (some i) := counters[frames.length]? | throw <| IO.userError "missing counter"
            let (mark, count) ← bounds t.locals i high
            let words := if lower then lowWords else highWords
            unless !seed.isEmpty && off.toNat == dest && mark ≤ k && k < count && words[k]? == some v do
              throw <| IO.userError "load outside pending interval"
            pending := some address
        reads := address :: reads
      | .instruction (.store32 off) | .instruction (.store8 off) =>
        let narrow := match kind with | .instruction (.store8 _) => true | _ => false
        unless narrow == (width == 1) do throw <| IO.userError "wrong store width"
        let .i32 v :: .i32 a :: _ := t.locals.values | throw <| IO.userError "bad store"
        let v := if narrow then v.toUInt8.toUInt32 else v
        let address := a.toNat + off.toNat
        let k := a.toNat / width
        if chain && t.calls.isEmpty then
          unless typed && frames.length == 1 && off.toNat == base && k < retained && fill == some (a,v) do
            throw <| IO.userError "unexpected wrapper store"
          lowWords ← put lowWords width base upper address v
          fill := none
          writes := v.toNat :: address :: writes
          c := next
          continue
        unless off.toNat == dest && k ≤ high do throw <| IO.userError "gap in scratch prefix"
        if !seed.isEmpty then
          let some (some i) := counters[frames.length]? | throw <| IO.userError "missing counter"
          match pending with
          | some saved =>
            let (mark, count) ← bounds t.locals i high
            unless saved == address && mark ≤ k && k < count do
              throw <| IO.userError "invalid write-back"
            pending := none
          | none =>
            unless t.locals.get i == some (.i32 k.toUInt32) do throw <| IO.userError "invalid append"
        if lower then
          lowWords ← put lowWords width base upper address v
        else
          highWords ← put highWords width upper stop address v
        high := max high (k+1)
        writes := v.toNat :: address :: writes
      | .instruction _ => pure ()
      | .administrative .exitControl => exits := exits + 1
      | .administrative .returnFromCall =>
        let .running caller := next.expr | throw <| IO.userError "missing caller"
        unless chain && caller.calls.isEmpty && t.locals.values == caller.locals.values do
          throw <| IO.userError "private call lost its results"
        if frames.length + 1 < helpers then
          -- Head is the top of the stack. Both returned words must survive
          -- the interpreter's own resumption of the wrapper.
          let [.i32 n, .i32 flag] := caller.locals.values | throw <| IO.userError "missing pair"
          unless t.code.isEmpty && pending.isNone && n.toNat ≤ high do
            throw <| IO.userError "unexpected intermediate"
          retained := n.toNat
          handoff := retained :: flag.toNat :: handoff
          high := 0
          exits := exits + 1  -- implicit end of producer
        else
          let .ret :: _ := t.code | throw <| IO.userError "expected consumer return"
        ends := writes.length / 2 :: reads.length :: ends
        frames := (← snapshot t.locals) :: frames
      | .administrative .finish =>
        unless chain && frames.length == helpers do throw <| IO.userError "unexpected implicit end"
        exits := exits + 1  -- implicit end of wrapper
        frames := (← snapshot t.locals) :: frames.reverse
      | .administrative .returnFromFunction =>
        let .ret :: _ := t.code | throw <| IO.userError "expected explicit return"
        frames := (← snapshot t.locals) :: frames.reverse
      | .host i =>
        let .call j :: _ := t.code | throw <| IO.userError "expected direct call"
        let .running caller := next.expr | throw <| IO.userError "host did not return"
        unless j == i && queries.length + attempts.length < args[4]!.toNat do
          throw <| IO.userError "unexpected or unfunded host call"
        if typed && i == ports then
          let [.i32 key, .i32 a] := t.locals.values | throw <| IO.userError "bad lookup stack"
          let [.i32 present, .i32 v, .i32 saved] := caller.locals.values
            | throw <| IO.userError "missing lookup reply"
          let some (.i32 left) := t.locals.get 4 | throw <| IO.userError "missing balance"
          unless t.calls.isEmpty && frames.length == 1 && loadedKey == some key && saved == a &&
              left.toNat + queries.length + 1 == args[4]!.toNat do
            throw <| IO.userError "invalid key, destination or balance"
          loadedKey := none
          if present == 1 then fill := some (a,v)
          let answer := if present == 1 then toString v else "-"
          queries := s!"{key}:{answer}" :: queries
        else
          unless i == attempts.length && (replies.take i).all (· == 0) do
            throw <| IO.userError "out-of-order offer"
          let .i32 n :: .i32 off :: _ := t.locals.values | throw <| IO.userError "bad publication"
          unless off.toNat == dest && n.toNat ≤ high do throw <| IO.userError "stale publication"
          if chain && (t.calls.length != 1 || frames.length + 1 != helpers) then
            throw <| IO.userError "only the consumer can publish"
          let .i32 ack :: _ := caller.locals.values | throw <| IO.userError "missing host reply"
          unless ack == replies[i]! do throw <| IO.userError "wrong reply"
          attempts := s!"{m.imports[i]!.name}:{ack}" :: attempts
      | _ => throw <| IO.userError "unexpected transition"
      c := next
    | .done [.i32 v] =>
      let out := match c.store.wasm.host with
        | none => "-"
        | some (off, values) => toString off ++ "|" ++ csv (values.map UInt32.toNat)
      if pending.isSome || loadedKey.isSome || fill.isSome then throw <| IO.userError "missing write-back"
      let final := c.store.wasm.mem
      for i in [lowWords.size:seed.size] do
        unless element final width (base + width*i) == seed[i]! do
          throw <| IO.userError "changed scratch suffix"
      for (start,words) in regions do
        for (word,i) in words.toList.zipIdx do
          unless element final inputWidth (inputWidth*(start+i)) == word do
            throw <| IO.userError "changed input"
      for i in [inputEnd:base] do
        unless final.read8 i.toUInt32 == 0xa5 do throw <| IO.userError "changed padding"
      for (startAt,words) in [(base,lowWords), (upper,highWords)] do
        for (word,i) in words.toList.zipIdx do
          unless element final width (startAt + width*i) == word do
            throw <| IO.userError "changed scratch"
      let counts := s!"{v} {steps - exits} {operands} {labels} {final.pages}"
      let accesses := s!"{csv reads.reverse} {csv writes.reverse} {csv tees.reverse}"
      let limits := if chain then 0 :: 0 :: ends.reverse else [reads.length, writes.length / 2]
      let log := if attempts.isEmpty then "-" else String.intercalate "," attempts.reverse
      let calls := if queries.isEmpty then "-" else String.intercalate "," queries.reverse
      IO.println s!"{counts} {accesses} {String.intercalate ";" frames} {csv handoff.reverse} {csv limits} {out} {log} {calls}"
      return
    | .trapped reason =>
      throw <| IO.userError s!"unexpected trap {reason.message}"
    | _ => throw <| IO.userError "expected one i32"
  throw <| IO.userError "probe step cap exhausted"

def main (argv : List String) : IO Unit := do
  let file :: tests :: count :: limits :: split :: extra := argv
    | throw <| IO.userError "expected WAT, inputs, readers, capacities and scratch boundary"
  let (stem, inputWidth, width, extra) := match extra with
    | "bytes" :: rest => ("runBytes", 1, 1, rest)
    | "byte-input" :: rest => ("runByteIn", 1, 4, rest)
    | _ => ("run", 4, 4, extra)
  -- The earlier "packed" flag denotes unequal reader capacities at either width.
  let (shaped, extra) := match extra with
    | "packed" :: rest => (true, rest)
    | _ => (false, extra)
  let seed ← match extra with
    | [] => pure #[]
    | [xs] => (·.toArray) <$> numbers xs
    | _ => throw <| IO.userError "expected one scratch seed"
  let readers := (← u32 count).toNat
  let caps := (← numbers limits).map UInt32.toNat
  unless caps.length == readers do throw <| IO.userError "expected one capacity per reader"
  unless shaped || caps.all (· == caps.headD 0) do throw <| IO.userError "inconsistent stride"
  let entry := if readers == 1 then stem else s!"{stem}{readers}"
  let m ← match Wasm.Decoder.Wat.decodeForVerification (← IO.FS.readFile file) with
    | .ok m => pure m
    | .error err => throw <| IO.userError err
  let some decl := m.memory | throw <| IO.userError "expected memory"
  let names := m.imports.map ImportDecl.name
  let typed := m.imports.getLast?.any (·.params == [.i32])
  let ports := names.take (names.length - typed.toNat)
  let sinks : List ImportDecl := ports.map fun name => ⟨"lorenz", name, [.i32, .i32], [.i32]⟩
  let reads : List ImportDecl := (names.drop ports.length).map fun name => ⟨"lorenz", name, [.i32], [.i32, .i32]⟩
  unless !ports.isEmpty && ports.length ≤ 16 && names == names.eraseDups && m.imports == sinks ++ reads &&
    (!typed || m.funcs.length ≥ 3) && readers > 0 && m.findExport entry == some names.length &&
    m.memoryExports == [("memory", 0)] && decl.data.isEmpty && !decl.is64 &&
    m.startFunc.isNone && m.importedMemories.isEmpty && m.memoriesWithinLimit &&
    m.importedGlobals.isEmpty && m.tables.isEmpty && m.elements.isEmpty &&
    m.tags.isEmpty && m.extraMemories.isEmpty do
    throw <| IO.userError "unsupported module profile"
  let base := ((inputWidth * caps.sum + width - 1) / width) * width
  let results : List (List ValueType) := m.funcs.map (·.results)
  let upper := (← u32 split).toNat
  match results, m.globals, m.globalExports with
  | [[.i32]], [], [] =>
    unless upper == (m.initialStore : Store Log).mem.pages * 65536 do throw <| IO.userError "invalid scratch boundary"
  | [.i32] :: rest, [g], [("scratch",0)] =>
    unless inputWidth == 4 do throw <| IO.userError "byte inputs require a single pass"
    let .i32 off := g.init | throw <| IO.userError "expected i32 scratch"
    let layout := if rest.length % 2 == 1 then base else upper
    -- Packed pipelines reserve the widest odd output between the buffers.
    -- Only a uniform layout also reserves at least one whole input stride.
    let gap := if shaped then 0 else 4 * caps.headD 0
    -- A word cap on the final output can require a wrapper even for
    -- one helper. In that case there are no producer pairs to return.
    unless rest == List.replicate (rest.length - 1) [.i32,.i32] ++ [[.i32]] &&
        (rest.length > 1 || upper == (m.initialStore : Store Log).mem.pages * 65536) &&
        !g.isMut && g.initExpr.isEmpty && off.toNat == layout && upper % 4 == 0 &&
        base + gap ≤ upper do
      throw <| IO.userError "invalid chain layout"
  | _, _, _ => throw <| IO.userError "unexpected functions or globals"
  for row in (← IO.FS.readFile tests).splitOn "\n" do
    unless row.isEmpty do measurePlugin m caps inputWidth width base upper seed typed row
