import Lorenz.Wasm
import Lorenz.Ingest
import Lorenz.Scalar

/-! Direct checks of the target. No native decision procedure is used. -/
namespace TargetTests
open Lorenz.Wasm

private def trap : Expr := .bin .div (.const 5) (.const 0)
private def safe : Expr := .branch (.get 0) (.const 9) trap
private def strict : Expr := .select (.const 9) trap (.get 0)

example : safe.eval (fun _ => 1) = some 9 := by decide
example : strict.eval (fun _ => 1) = none := by decide
example : (Expr.bin .shl (.const 7) (.const 32)).eval (fun _ => 0) = some 7 := by decide
example : safe.cost = ⟨5,2,1⟩ := by decide

-- The source can rule out an expensive arm that would trap. That
-- cannot justify hoisting both operands into an eager select.
example : safe.analyze (fun _ => ⟨1,100⟩) = some ⟨⟨9,9⟩,⟨3,1,1⟩⟩ := by decide
example : safe.analyze (fun _ => Range.any) = none := by decide
example : strict.analyze (fun _ => ⟨1,100⟩) = none := by decide
example : (Expr.bin .rem (.get 0) (.const 10)).analyze (fun _ => Range.any) =
    some ⟨⟨0,9⟩,⟨3,2,0⟩⟩ := by decide

private def sum : Module :=
  ⟨1,.save (.bin .mul (.get 0) (.get 0)) (.ret (.bin .add (.get 0) (.get 1))),.empty⟩

example : sum.bill 100 = ⟨⟨8,2,0⟩,2,0,100⟩ := by decide
example : sum.execute 100 (fun _ => 3) (sum.bill 100) = some (12,0) := by decide
example : sum.execute 100 (fun _ => 3) {sum.bill 100 with stack := 1} = none := by decide
example : sum.execute 100 (fun _ => 3) {sum.bill 100 with ops := 7} = none := by decide
example : sum.execute 100 (fun _ => 3) {sum.bill 100 with locals := 1} = none := by decide
example : safe.run (fun _ => 1) 2 [] 5 0 = none := by decide

-- The old input is needed by one branch, so the first assignment
-- must keep it live. The second assignment may reuse the saved slot.
private def live : Body :=
  .save (.bin .mul (.get 0) (.get 0))
    (.save (.bin .add (.get 1) (.get 1))
      (.ret (.branch (.get 2) (.get 0) (.get 2))))

private def recycled : Body :=
  .save (.bin .mul (.get 0) (.get 0))
    (.update 1 (.bin .add (.get 1) (.get 1))
      (.ret (.branch (.get 1) (.get 0) (.get 1))))

example : (Kernel.Block.read 1 recycled false).isSome = true := by decide +kernel

-- Range and cost analyses must use the most recent value, including
-- when the new value makes a trapping branch unreachable.
private def changed : Body :=
  .update 0 (.const 0) (.ret (.branch (.get 0) trap (.const 7)))

example : changed.eval (fun _ => 1) 1 = some 7 := by decide +kernel
example : changed.run 1 1 (fun _ => 1) 1 6 = some (7,0) := by decide +kernel
example : changed.run 1 1 (fun _ => 1) 1 5 = none := by decide +kernel
example : changed.analyze (fun _ => Range.any) 1 = some ⟨⟨7,7⟩,⟨6,1,1⟩⟩ :=
  by decide +kernel

private def roundTrip (m : Module) : IO Unit := do
  match decode m.encode with
  | .error err => throw (IO.userError err)
  | .ok got => unless got = m do throw (IO.userError "binary round trip changed the module")

def binary (out : Option String) : IO Unit := do
  let sample : Module :=
    ⟨1,.save (.bin .mul (.get 0) (.get 0))
      (.ret (.branch (.get 0) (.bin .add (.get 1) (.get 0)) (.const 7))),
      ByteArray.mk #[0,1,2,3]⟩
  unless Reuse.allocate 1 live = some recycled do
    throw (IO.userError "allocator lost a value needed by a later branch")
  roundTrip sum
  roundTrip ⟨1,recycled,.empty⟩
  roundTrip ⟨1,changed,.empty⟩
  roundTrip sample
  if let some path := out then IO.FS.writeBinFile path sample.encode
  for i in [0,1,63,64,127,128,255,256,8191,8192,2^20,2^27,2^30,2^31,2^32-1] do
    for w in [BitVec.ofNat 32 i,-BitVec.ofNat 32 i] do
      roundTrip ⟨0,.ret (.const w),.empty⟩
  for op in [Bin.eq,.ne,.lt,.gt,.le,.ge,.add,.sub,.mul,.div,.rem,.band,.bor,.xor,.shl,.shr] do
    roundTrip ⟨2,.ret (.eqz (.bin op (.get 1) (.get 0))),.empty⟩
  roundTrip ⟨1,.ret strict,.empty⟩
  let bytes := sample.encode
  for n in [:bytes.size] do
    if let .ok _ := decode (bytes.extract 0 n) then throw (IO.userError "accepted truncation")
  let invalid : List Module :=
    [⟨0,.ret (.get 0),.empty⟩,⟨0,.save (.get 0) (.ret (.get 0)),.empty⟩]
  for bad in bytes.push 0 :: invalid.map Module.encode do
    if let .ok _ := decode bad then throw (IO.userError "accepted malformed module")

def receipts : IO Unit := do
  -- The zero charge and the old release payload have a fixed wire image.
  -- Publishing changes exactly one event tag.
  let held : Lorenz.Buffer := ⟨[127,128],257,by decide⟩
  let start := header ++ ByteArray.mk #[0,0,0,0,0,0,1]
  for (tag,e) in [(1,Lorenz.Store.Event.drop held),(4,.publish held)] do
    let wire := start ++ ByteArray.mk #[tag,129,2,2,127,128,1]
    let r : Receipt := ⟨.zero,[e]⟩
    unless r.write header == wire do throw (IO.userError "changed buffer encoding")
    let .ok (some decoded) := output wire 4 0 | throw (IO.userError "unreadable release")
    unless decoded = r do throw (IO.userError "changed release channel")
    for bad in [#[tag,0,1,42],#[tag,1,1,128,128,128,128,16],#[tag,1,1,128,128,128,128,128,0]] do
      if let .ok _ := output (start ++ ByteArray.mk bad) 4 0 then
        throw (IO.userError "accepted an invalid capacity or word")
  let scratch : Lorenz.Buffer := ⟨[0,127,128,4294967295],2^33,by decide⟩
  let sample : Receipt := ⟨⟨⟨2^70,-2^32⟩,⟨3,2⟩,⟨1,0⟩⟩,
    [.quota "α" (.grant 0),.quota "α" (.short 255 255),.ready 128,.refused 5 2,
      .publish held,.drop scratch,.publish .empty]⟩
  let bytes := (sample.anchor 10).write header
  let .ok (some recovered) := output bytes 4 10 | throw (IO.userError "reading receipt")
  unless sample = recovered do throw (IO.userError "lossy record")
  let audit := recovered.trace.filterMap Lorenz.Store.Event.buffer?
  let publicOnly := recovered.trace.filterMap Lorenz.Store.Channel.published.buffer?
  unless audit == [held,scratch,.empty] && publicOnly == [held,.empty] do
    throw (IO.userError "lost release order")
  for n in [:bytes.size] do
    if let .ok _ := output (bytes.extract 0 n) 4 10 then
      throw (IO.userError "accepted a truncated receipt")
  for early in [false,true] do
    let p := Lorenz.Ingest.program early
    let .ok t := Pool.partition p | throw (IO.userError "storage partition failed")
    for cells in (List.range 20 ++ [Pool.top - 1]) do
      let [r] := t.rows.filter fun r => r.lo ≤ cells && cells < r.hi
        | throw (IO.userError "overlap or gap")
      for steps in [0,50,56,100] do
        let b : Lorenz.Budget := ⟨steps,cells,3⟩
        let planned := (r.result b).map (Receipt.restore cells)
        unless planned = Pool.reference p b do throw (IO.userError "interval mismatch")

-- Handwritten code outside the search procedure. Validation must accept
-- both lowerings, and reject a changed gate even with a valid body.
def validate : IO Unit := do
  let p : Lorenz.Verify.Program := .tick 5
  let .ok table := Pool.partition p | throw (IO.userError "no tick table")
  let image := Receipt.write header ⟨.tick 5,[]⟩
  let gate : Expr := .bin .lt (.get 0) (.const 5)
  let ready : Expr := .const 4
  let deny : Expr := .const 0
  let module := fun e data => Module.encode ⟨3,.ret e,data⟩
  for e in [Expr.branch gate deny ready, .select deny ready gate] do
    let bytes := module e image
    match Pool.validate table bytes with
    | .error msg => throw (IO.userError msg)
    | .ok c =>
      for n in [4,5,6,Pool.top-1] do
        let b : Lorenz.Budget := ⟨n,0,0⟩
        unless Pool.run bytes (Pool.inputs b) c.bill = some (Pool.reference p b) do
          throw (IO.userError "bad hand-coded entry")
  let wrong := Receipt.write header ⟨.tick 4,[]⟩
  for bytes in [module (.branch gate ready deny) image,module (.select deny ready gate) wrong,
      module ready image,module deny image,module trap image] do
    if let .ok _ := Pool.validate table bytes then throw (IO.userError "accepted invalid target")

def dispatch : IO Unit := do
  let p := Lorenz.Ingest.program false
  let .ok table := Pool.partition p | throw (IO.userError "ingest partition")
  let .ok candidate := Pool.compile table {} | throw (IO.userError "no dispatch")
  let .ok baseline := Pool.compile table {baseline := true} | throw (IO.userError "no baseline")
  let .ok flat := Pool.compile table {limits := [(.control,0)]}
    | throw (IO.userError "no flat dispatch")
  let .ok shallow := Pool.compile table {limits := [(.stack,2)]}
    | throw (IO.userError "no shallow dispatch")
  unless candidate.best.bill.ops < baseline.best.bill.ops && flat.best.bill.control == 0 &&
      shallow.best.bill.stack ≤ 2 && flat.best.bill.bytes < candidate.best.bill.bytes do
    throw (IO.userError "expected a meaningful budget tradeoff")
  for a in candidate.frontier ++ [baseline.best] do
    for cells in [0,6,7,8,9,10,11,12,Pool.top-1] do
      for steps in [0,50,57,100] do
        let b : Lorenz.Budget := ⟨steps,cells,3⟩
        unless Pool.run a.bytes (Pool.inputs b) a.bill = some (Pool.reference p b) do
          throw (IO.userError "execution mismatch")
  if let .ok _ := Pool.compile table {limits := [(.ops,candidate.best.bill.ops - 1)]} then
    throw (IO.userError "ignored work limit")
  let .ok alt := Pool.partition (Lorenz.Ingest.program true) | throw (IO.userError "second partition")
  if let .ok _ := Pool.validate alt candidate.best.bytes then
    throw (IO.userError "validated against different cleanup order")

def helper (body : String) : IO Lorenz.Scalar.Helper := do
  let src := "f(word x, word y) returns word steps infer { return " ++ body ++ "; }"
  let (h,[]) ← IO.ofExcept (Lorenz.Scalar.parseHelper [] (← IO.ofExcept (Lorenz.Scalar.lex src)))
    | throw (IO.userError "leftover tokens")
  return h

def words : IO Unit := do
  let binary := fun body => Module.encode ⟨2,body,.empty⟩
  let constant ← helper "x + 4294967295 + 8"
  let original ← IO.ofExcept (Kernel.source constant)
  let seven : Body := .ret (.bin .add (.get 0) (.const 7))
  let _ ← IO.ofExcept (Kernel.validate original (binary seven))
  let eight : Body := .ret (.bin .add (.get 0) (.const 8))
  if let .ok _ := Kernel.validate original (binary eight) then throw (IO.userError "wrong offset")
  for (op,s) in [(Bin.shl,"<<"),(.shr,">>"),(.div,"/"),(.rem,"%")] do
    let f ← helper ("x " ++ s ++ " y")
    let t ← IO.ofExcept (Kernel.source f)
    let unsafeCode := binary (.ret (.bin op (.get 0) (.get 1)))
    if let .ok _ := Kernel.validate t unsafeCode then throw (IO.userError "unchecked operand")
    let safeCode := binary (.ret (Kernel.guardOp op (.get 0) (.get 1)))
    let _ ← IO.ofExcept (Kernel.validate t safeCode)
  let reduced ← helper "(x & 3) | (x & 12)"
  let t ← IO.ofExcept (Kernel.source reduced)
  let c ← IO.ofExcept (Kernel.validate t (binary (.ret (.bin .band (.get 0) (.const 15)))))
  unless (Kernel.feedback c).val == 15 && reduced.upper > 15 do
    throw (IO.userError "target result inference")

private def parse (s : String) (prior : List Lorenz.Scalar.Helper := []) :
    Except String Lorenz.Scalar.Helper := do
  let (h,[]) ← Lorenz.Scalar.parseHelper prior (← Lorenz.Scalar.lex s)
    | throw "leftover tokens in test helper"
  return h

def feedback : IO Unit := do
  let lane := fun (clause : String) =>
    "lane(word x) returns word steps infer " ++ clause ++ " { return (x & 12) | (x & 7); }"
  let original ← IO.ofExcept (parse (lane ""))
  let src ← IO.ofExcept (Kernel.source original .contract)
  let h ← IO.ofExcept (parse (lane "ensures result <= 15"))
  let some proof := h.rangeWitness | throw (IO.userError "no stored witness")
  let cert ← IO.ofExcept (Kernel.validate src proof.bytes)
  unless h.upper == 15 && (Kernel.feedback cert).val == 15 &&
      proof.proved == 15 && proof.prior == original.upper && proof.prior > 15 &&
      original.cost == h.cost do throw (IO.userError "invalid range transfer")
  if let .ok _ := parse (lane "ensures result <= 14") then
    throw (IO.userError "unsound range transfer")
  if let .ok _ := Kernel.compile original {baseline := true} (some 15) then
    throw (IO.userError "baseline range analysis assumed a requested bound")
  let _ ← IO.ofExcept (Kernel.compile original {} (some 15))
  let client := "g(word y) returns word steps infer ensures result <= 16 { return lane(y) + 1; }"
  let _ ← IO.ofExcept (parse client [h])
  if let .ok _ := parse client [original] then
    throw (IO.userError "unpublished result leaked through a call")

end TargetTests

def main (args : List String) : IO Unit := do
  TargetTests.binary args.head?
  TargetTests.receipts
  TargetTests.validate
  TargetTests.dispatch
  TargetTests.words
  TargetTests.feedback
  IO.println "WebAssembly target laws passed"
