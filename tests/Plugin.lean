import Lorenz.Plugin
import Proofs.Receive
import Proofs.GatherFrame
import Proofs.MergePlugin
import Proofs.UnpackBytes
import Proofs.HistogramBytes
import Proofs.DeltaBytes
import Proofs.TopKBytes
import Proofs.CountTopK
import Proofs.TelemetryBytes
import Proofs.FramedPayout
import Proofs.ReturnPayout
import Proofs.FramedHistogram

/-! Replay actual stream providers through the plugin machine. -/
open Lorenz Lorenz.Library.Frames Lorenz.Plugin

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def casesFor (provider : Stream.Func) (rate ops depth : Nat) : IO Unit := do
  if h : provider.readers.length = 1 ∧ provider.returnsWord = true then
    let e : Entry := ⟨provider,4096,by omega,h.2,none,[]⟩
    let c ← IO.ofExcept (prepare e)
    let p := c.plan
    let bytes := Emit.module p
    let cert ← IO.ofExcept (certify c bytes)
    check (cert.bill.pages == 1 && cert.bill.locals == 10) "frame layout"
    check ((read p (bytes.push 0)).isOk == false) "trailing data"
    let input := [42,0,0,7,0,1]
    -- Restrict every access. Reducing either interval by a single word
    -- must trap. Refusing admission is safe even with no accessible memory.
    let fresh : Memory.Words := fun i => input[i]?.getD 0xdecafbad
    let invoke := fun bytes steps mask =>
      Memory.invoke p bytes fresh [6] steps 12 1 1 [] (· == [42,0,7]) mask
    check (decide (invoke bytes 59 (Memory.regions p [6] 3) = some ⟨4,some [42,0,7]⟩))
      "flat memory payload"
    check ((invoke bytes 59 (Memory.regions p [5] 3)).isNone) "last input word unguarded"
    check ((invoke bytes 59 (Memory.regions p [6] 2)).isNone) "last output word unguarded"
    check (decide (invoke bytes (rate * 6 + 10 |> BitVec.ofNat 32) (Memory.regions p [0] 0) =
      some ⟨0,none⟩)) "denial touched memory"
    check ((invoke (bytes.push 0) 0 {}).isNone) "invalid bytes reached admission"
    let sample := p.tally [input] [] 59 12 1 1
    check (decide (sample = ⟨ops,3,depth⟩)) s!"path count {repr sample}"
    for (xs, payload) in [(input,some [42,0,7]), ([0,1],some []), ([],none),
        ([0,1,0,1],none), ([0,0,0,1,7],none), ([4294967295,0,1],some [4294967295])] do
      let work := rate * xs.length + 11
      let cells := 2 * xs.length
      for (a,b,f,q,reply) in [(work,cells,1,1,true),(work,cells,1,0,true),
          (work,cells,1,1,false),(work-1,cells,1,1,true),(work,cells,0,1,true),
          (work,cells-1,1,1,true)] do
        let args := allowance (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 f)
        let r := e.run [xs] [] args q (fun _ => reply)
        let visible := if a < work || b < cells || f == 0 || q == 0 then none else payload
        check (decide (r.sent = visible)) "incorrect call"
        let y := execute p bytes [xs] [] (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
          (BitVec.ofNat 32 f) (BitVec.ofNat 32 q) (fun _ => reply)
        check (decide (y = some r)) "source and decoded module disagree"
        let memory : Memory.Words := fun i => xs[i]?.getD 0xdecafbad
        let (z,measured) := Memory.invokeMeter p bytes memory [BitVec.ofNat 32 xs.length]
          (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 f) (BitVec.ofNat 32 q)
          [] (fun _ => reply) (Memory.regions p [xs.length] (provider.run [xs] []).1.length)
        check (decide (z = y)) "flat and logical executions disagree"
        let expected := p.tally [xs] [] (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
          (BitVec.ofNat 32 f) (BitVec.ofNat 32 q)
        check (decide (measured = expected)) "flat and logical instruction counts disagree"
  else throw (IO.userError "invalid frame provider")

private def checkDeployment {src bytes cap} (r : Replay src bytes cap) : IO Unit := do
  let p ← IO.ofExcept (Plugin.select r.entry {} [] none none [])
  check (p.bytes.data == bytes.data) "module differs from the kernel-checked fixture"
  check (decide (r.certificate.bill = cap)) "deployment price changed"

private def testPrice (b : Loan.Bound) (inputs : List Nat) : IO Unit := do
  let some gate := price b | throw (IO.userError "price gate missing")
  for n in inputs do
    let v := gate.eval (fun _ => BitVec.ofNat 32 n)
    check ((v.map BitVec.toNat) == some (b.eval n)) s!"wrong gate at {n} for {b}"

private def prices : IO Unit := do
  let edges := (List.range 32).flatMap fun i => [2^i-1, 2^i, 2^i+1]
  testPrice .depth (edges ++ [2^32-1])
  for k in [0,1,17,2^32-1,2^32,2^40] do
    testPrice (.capped k) (edges ++ [2^32-1])
  let line : Loan.Bound := .mul (.lit 6) .size
  let curve : Loan.Bound := .add (.mul .size .size) (.lit 6)
  check (line.crossing curve == none && curve.crossing line == none) "two switches needed"
  testPrice (.join line curve) (List.range 14)
  let big : Loan.Bound := .lit (2^40)
  check (big.crossing .size == some (2^40)) "large threshold"
  testPrice (.mul (.join big .size) (.lit 0)) edges
  check (Loan.Bound.crossing (.lit 2) .size == some 2) "width crossing"
  let bulky := (List.range 16).foldl (fun b _ => Loan.Bound.join b .depth) line
  check (price bulky |>.isSome) "dominance collapsed the nested gate"

private def early : IO Unit := do
  let files ← IO.ofExcept (← Modules.graph "examples/plugins/readings.lor")
  let .ok project := Modules.elaborate files | throw (IO.userError "loading readings")
  let e ← IO.ofExcept (Plugin.parse project)
  let c ← IO.ofExcept (prepare e)
  let p := c.plan
  let bytes := Emit.module p
  let _ ← IO.ofExcept (certify c bytes)
  check ((p.bound 4096).ops == 135215) "early rejection charged on continuing visits"
  let onlyFirst := Code.scan 0 5 (.seq .stop (.emit (.get 5)))
  check ((onlyFirst.ceiling 0).ops == 8 && (onlyFirst.ceiling 1).ops == 14 &&
    (onlyFirst.ceiling 1000000).ops == 14) "unreachable suffix increased the ceiling"
  check ((onlyFirst.ceilingAt 4096 [0,4096]).ops == 8 &&
    (onlyFirst.ceilingAt 4096 [1,0]).ops == 14 &&
    (onlyFirst.ceilingAt 4096 [4096,0]).ops == 14) "wrong reader or exit in request ceiling"
  -- Admit 4,096 words but trap on every access except the first load.
  let attempt := fun reads => Memory.invokeMeter p bytes (fun _ => 0) [4096]
    122904 8192 1 1 [10,5000] (fun _ => true) (Memory.regions p [reads] 0)
  check ((attempt 0).1.isNone) "missing first load"
  let (result,cost) := attempt 1
  check (decide (result = some ⟨1,none⟩)) "read or wrote after break"
  check (cost.ops == 56) "charged the back edge of a terminated scan"

private def multiple : IO Unit := do
  let text := "
    stream mix(mut array out, array a, array b, array c, word tag) returns word steps infer {
      emit out tag + len(a) + len(b) + len(c);
      for z in c { emit out z; }
      for y in b { emit out y; }
      for x in a { emit out x; }
      return 1;
    }
    plugin mix upto 8 publish with quota(Calls);"
  let some client := Plugin.client? ⟨"mix.lor",[("mix.lor",text)]⟩
    | throw (IO.userError "loading three readers")
  let e := client.parsed
  let c ← IO.ofExcept (prepare e)
  let p := c.plan
  let bytes := Emit.module p
  let _ ← IO.ofExcept (certify c bytes)
  let rs : Stream.Readers := [[10],[],[24,25,26]]
  let q := e.quote (sizes rs)
  check (p.exportName == "run3" && p.scratch == 24 && q.cells == 14) "multi-reader layout"
  -- Leave a gap for the empty reader. The last reader sets the price.
  let mem : Memory.Words := fun i => match i with
    | 0 => 10 | 16 => 24 | 17 => 25 | 18 => 26 | _ => 0xdecafbad
  let steps := BitVec.ofNat 32 q.steps
  -- The longest-reader preamble writes a local outside the cursors.
  -- The result alone cannot tell whether the machine preserved it.
  let initial := Memory.start rs [7] steps 14 1 1 mem
  for after in [Memory.run p initial, (Memory.meter p initial).1] do
    check (after.map (·.env p.top) == some 3) "lost the maximum length local"
  let payload : List Wasm.Word := [11,24,25,26,10]
  let attempt := fun lens work cells mask =>
    Memory.invokeMeter p bytes mem lens work cells 1 1 [7] (· == payload) mask
  let (answer,cost) := attempt [1,0,3] steps 14 (Memory.regions p [1,0,3] 5)
  check (decide (answer = some ⟨4,some payload⟩)) "wrong reader or word argument"
  check (decide (cost = p.tally rs [7] steps 14 1 1)) "multi-reader instruction count"
  check ((attempt [1,0,3] steps 14 (Memory.regions p [1,0,2] 5)).1.isNone) "last reader not guarded"
  let closed := Memory.regions p [] 0
  check (decide ((attempt [1,0,3] steps 13 closed).1 = some ⟨0,none⟩)) "underfunded inputs"
  check (decide ((attempt [1,0,3] (steps-1) 14 closed).1 = some ⟨0,none⟩)) "underfunded scans"
  let (denied,fee) := attempt [1,9,3] steps 14 closed
  check (decide (denied = some ⟨0,none⟩) && fee.ops == 20) "length gate skipped middle reader"

private def lookup : IO Unit := do
  let file := "examples/plugins/gather.lor"
  let text ← IO.FS.readFile file
  let some client := Plugin.client? ⟨file,[(file,text)]⟩ | throw (IO.userError "loading gather")
  let choice ← IO.ofExcept (Plugin.select client.parsed {} [] none none [])
  let p := choice.checked.plan
  let bytes := choice.bytes
  let cert ← IO.ofExcept (validate client.parsed bytes)
  check (bytes.data == Library.Gather.bytes.data) "gather bytes differ from the verified deployment"
  check (decide (cert.bill = Library.Gather.cap)) "gather deployment price changed"
  -- A hit must read exactly the requested table position. An invalid
  -- index must never touch the table, even if shifting it would wrap.
  let attempt := fun k load store =>
    let mem : Memory.Words := fun i => if i = p.limit then k else 53
    let allowed : Memory.Access := {load := fun i => i == p.limit || load i, store}
    Memory.invokeMeter p bytes mem [3,1] 17 5 1 1 [] (fun _ => true) allowed
  let yes := attempt 2 (· == 2) (· == p.scratch)
  check (decide (yes.1 = some ⟨4,some [53]⟩)) "indexed load used an unexpected address"
  check ((attempt 2 (fun _ => false) (fun _ => true)).1.isNone) "lookup skipped its load"
  check ((attempt 2 (· == 2) (fun _ => false)).1.isNone) "lookup skipped its store"
  for k in [3, 1073741824, 4294967295] do
    let no := attempt k (fun _ => false) (fun _ => false)
    check (decide (no.1 = some ⟨1,none⟩) && no.2.ops < yes.2.ops) "miss touched memory or published"

private def reductions : IO Unit := do
  let bad : Wasm.Expr := .bin .div (.const 1) (.const 0)
  let initial : State := { params := fun _ => 0 }
  let guarded : Code := .branch (.eqz (.const 1)) (.emit bad) (.emit (.const 7))
  let eager : Code := .emit (.select bad (.const 7) (.const 0))
  let empty : Code := .branch bad .skip .skip
  check (((guarded.optimize.eval [] initial).map State.output) == some [7]) "forced inactive arm"
  check ((eager.optimize.eval [] initial).isNone) "dropped eager select operand"
  let conditional : Code := .branch (.get 0) (.emit bad) (.emit (.const 1))
  check ((conditional.predicate.eval [] initial).isSome) "speculated a trapping expression"
  let test : Code := .branch bad (.seq .skip (.emit (.const 1))) (.seq .skip (.emit (.const 2)))
  check ((test.predicate.eval [] { initial with stopped := true }).isNone) "suppressed a trapping test"
  check ((empty.optimize.eval [] initial).isNone) "dropped trapping test"
  let stopped : Code := .seq .skip (.emit bad)
  check ((stopped.optimize.eval [] { initial with stopped := true }).isSome)
    "removed leading guard while stopped"
  let short : Code := .seq .stop (.emit bad)
  check ((short.optimize.eval [] initial).isSome) "forced suffix after stop"

private def payout : IO Unit := do
  for fast in [false,true] do
    let r := Library.Payout.deployed fast
    checkDeployment r
    -- The first policy record wins. Both providers reject the same
    -- payment, but only the first one writes to scratch before rejecting.
    let batch : List Scalar.Word := [3,1]
    let policy : List Scalar.Word := [3,0,3,1]
    let mem : Memory.Words := fun i =>
      if i < 512 then batch[i]?.getD 0 else policy[i-512]?.getD 0
    let invoke := fun steps access => r.invoke mem [2,4] steps 8 1 1 [1] (fun _ => true) access
    check (decide (invoke 269 {} = some ⟨1,none⟩)) "payout used a later cap"
    check (decide (invoke 268 {load := fun _ => false, store := fun _ => false, pending := fun _ _ _ => false} = some ⟨0,none⟩))
      "payout denial accessed memory"
    let noStores := invoke 269 (Memory.regions r.plan [2,4] 0)
    check (noStores.isSome == fast) "payout scratch on invalid data"
  check (decide (Library.Payout.Natural.expected [3,0xffffffff,3,2] [3,1] 1 = none))
    "payout reference wrapped a natural sum"

private def checkChoice (c : Pipeline) (bytes : ByteArray) (cap : Wasm.Bill) : IO Unit := do
  let choice ← IO.ofExcept (Pipeline.select c {} [] none none [])
  check (choice.bytes.data == bytes.data) "pipeline solver and verified bytes differ"
  check (decide (choice.bill = cap)) "pipeline deployment price changed"

private def checkChain {src bytes cap} (r : Chain.Replay src bytes cap) : IO Unit :=
  checkChoice r.client.parsed.pipeline bytes cap

private def checkPipeline {src bytes cap} (r : Pipeline.Replay src bytes cap) : IO Unit :=
  checkChoice r.client.parsed bytes cap

private def framed : IO Unit := do
  checkPipeline Library.CountTopK.deployed
  checkPipeline Library.Telemetry.deployed
  checkPipeline Library.FramedHistogram.deployed
  checkPipeline Library.ReturnPayout.deployed
  checkChain Library.GatherFrame.deployed
  checkChain Proofs.Delta.deployed
  checkChain Library.TopK.deployed
  let wire : List Scalar.Word := [7,10,8,5,7,3,0,1]
  let policy : List Scalar.Word := [7,20,8,5]
  let mem : Memory.Words := fun i =>
    if i < 512 then wire[i]?.getD 99 else policy[i-512]?.getD 99
  let blocked : Memory.Access := {load := fun _ => false, store := fun _ => false, pending := fun _ _ _ => false}
  let payload : List Scalar.Word := [7,13,8,5]
  for fast in [false,true] do
    for once in [false,true] do
      let r := Library.FramedPayout.deployed fast once
      checkChain r
      let invoke := fun n steps mask => r.invoke mem [n,4] steps 28 1 1 [18] (· == payload) mask
      check (decide (invoke 8 2063 ⟨blocked,blocked⟩ = some ⟨0,none⟩)) "denial used a helper"
      check (decide (invoke 7 2064 ⟨{},blocked⟩ = some ⟨1,none⟩)) "truncated frame reached payout"
      let first := Memory.regions r.plan.first [8] 6
      let last := fun k => Memory.regions r.plan.last [k,4] 4
      check (decide (invoke 8 2064 ⟨first,last 6⟩ = some ⟨4,some payload⟩))
        "framed payout read beyond the six retained words"
      check (invoke 8 2064 ⟨first,last 5⟩).isNone "missing intermediate word was ignored"

def main : IO Unit := do
  framed
  payout
  reductions
  lookup
  multiple
  early
  prices
  checkDeployment Library.MergePlugin.deployed
  checkDeployment Library.Unpack.deployed
  checkDeployment Library.Histogram.deployed
  checkDeployment Library.Receive.original
  checkDeployment Library.Receive.replacement
  casesFor decoder.provider 8 226 6
  casesFor fast.provider 7 234 5
  IO.println "Checked plugin calls, decoded operations and source receipts"
