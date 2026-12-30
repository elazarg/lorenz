import Lean.Data.Json
import Lorenz.Plugin.Lookup.Prediction
import Lorenz.Plugin.Lookup.Source

/-! Exercise the observations on the payment policy and on a pipeline
with repeated keys, an interruption and two publication destinations. -/
open Lorenz Lorenz.Plugin Lorenz.Plugin.Lookup Lorenz.Scalar

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def script (contents : String) : IO (Spec × Ports × Pipeline) := do
  let tokens ← IO.ofExcept (Scalar.lex contents)
  let .ok root := Modules.elaborate [⟨"lookup.lor",[],tokens,{}⟩] | throw (IO.userError "bad script")
  let client ← IO.ofExcept (Lookup.parse root)
  let some s := client.lookup | throw (IO.userError "lookup absent")
  let .inr c := client.priced | throw (IO.userError "missing pipeline")
  return (s,client.ports,c)

private def table (k : Word) : Reply := .found (if k == 501 then 3500 else 1200)

private def accept : Delivery.Host := fun _ _ => .accept
private def backup : Delivery.Host := fun p _ => if p == "first" then .refuse else .accept
private def abort : Delivery.Host := fun _ _ => .abort

open Lean (Json toJson)

private def qjson (q : Query) : Json :=
  Json.mkObj <| [("key", toJson q.key.toNat)] ++ match q.reply with
    | .found v => [("value", toJson v.toNat)]
    | .missing => [("value", Json.null)]
    | .abort => [("aborted", toJson true)]

private def ajson (a : Delivery.Attempt) : Json :=
  Json.mkObj [("port", toJson a.port),("accepted", match a.reply with
    | .accept => toJson true | .refuse => toJson false | .abort => Json.null)]

private def sample (dir : System.FilePath) (nm : String) (s : Spec) (ports : Ports) (c : Pipeline) (xs args : List Word)
    (key : Word) : IO Unit := do
  let rs := [xs]
  let q := c.quote [xs.length] args
  let choice ← IO.ofExcept (Pipeline.selectPorts ports c {} [] none none [] [] (some s))
  let mem : Memory.Words := fun i => xs[i]?.getD 0xdeadbeef
  let probe := observation s ports c rs args table
  let step := {q with steps := q.steps-1}
  let cell := {q with cells := q.cells-1}
  let frame := {q with frames := 0}
  let low := fun k => if k == key then Reply.missing else table k
  let lost := fun k => if k == key then Reply.abort else table k
  let word := BitVec.ofNat 32
  let go := fun bytes (b : Budget) calls h host =>
    invoke s ports choice.checked.image bytes mem [word xs.length]
      (word b.steps) (word b.cells) (word b.frames) (word calls) args h host
  check (go (choice.bytes.push 0) step 0 table accept).1.isNone
    "a malformed image must fail even on denial"
  IO.FS.writeBinFile (dir / (nm ++ ".wasm")) choice.bytes
  let traces ← IO.FS.Handle.mk (dir / (nm ++ ".jsonl")) .write
  for b in [q,step,cell,frame] do
    for (h,hi) in [table,low,lost].zipIdx do
      for (host,pi) in [accept,refuse,backup,abort].zipIdx do
        for calls in [0,1,2,3,4,5,6,100] do
          let expected := (predict probe b calls host).restrict h
          let r := expected.publication
          let out := Json.mkObj [
            ("status",toJson r.status), ("sent",toJson <| r.sent.map (List.map BitVec.toNat)),
            ("spent",toJson expected.spent), ("remaining",toJson (calls-expected.spent)),
            ("queries", toJson (expected.queries.map qjson)), ("attempts", toJson (r.attempts.map ajson))]
          traces.putStrLn (Json.arr #[toJson (xs.map BitVec.toNat),
            toJson ([b.steps,b.cells,b.frames,calls] ++ args.map BitVec.toNat), toJson hi, toJson pi, out]).compress
          let actual := run s ports c rs args b calls h host
          check (decide (actual = expected)) "changed receipt at a shorter grant"
          let (got,cost) := go choice.bytes b calls h host
          check (decide (got = some expected)) "different checked binary receipt"
          check (cost.ops ≤ choice.bill.ops) "operation overrun"
          check (decide (actual = denied ↔ b ≠ q)) "wrong denial or trap"

private def payment (dir : System.FilePath) : IO Unit := do
  let graph ← IO.ofExcept (← Modules.graph "examples/plugins/allowance-rows.lor")
  let .ok project := Modules.elaborate graph | throw (IO.userError "bad policy")
  let client ← IO.ofExcept (Lookup.parse project)
  let some s := client.lookup | throw (IO.userError "policy lookup missing")
  let .inr c := client.priced | throw (IO.userError "policy pipeline missing")
  let batch := [501,2500,733,1200,501,700]
  let q := c.quote [6] [4400]
  let expected : Receipt := ⟨[⟨501,.found 3500⟩,⟨733,.found 1200⟩],
    some 3,some [501,3200,300,733,1200,0],[⟨"publish",.refuse⟩]⟩
  let obs := observation s client.ports c [batch] [4400] table
  check (decide (obs = some (⟨577,24,1⟩,expected))) "payment probe"
  let calls := probeCalls s client.ports c [batch] [4400]
  check (calls == 4 && expected.spent == 3) "credit bound should cover three payees"
  let oneShort := predict obs q 2 accept
  check (decide (oneShort = stopped .exhausted expected.queries)) "unpaid publication"
  let low := fun k => if k == 733 then Reply.found 1199 else table k
  let changed := run s client.ports c [batch] [4400] q 3 low accept
  check (changed.publication.status == some 1 && (predict obs q 3 accept).publication.status == some 4)
    "a changed successful limit requires a new observation"
  sample dir "allowance" s client.ports c batch [4400] 733


private def echo (read emit : String) :=
  "stream ask(mut array out, array keys) returns word steps infer {
     " ++ read ++ " return 1;
   }
   stream report(mut array dst, array values) returns word steps infer {
     for x in values { emit dst " ++ emit ++ "; } return 1;
   }
   plugin ask upto 8 lookup stock stride 1 key 0 into 0 upto 4
     then report publish to first else backup with quota(Calls);"

private def controls (dir : System.FilePath) : IO Unit := do
  let copy := "for k in keys { emit out k; }"
  let (s,p,c) ← script (echo copy "x")
  let xs := [501,501,733]
  let rs := [xs]
  let q := c.quote [3] []
  let obs := observation s p c rs [] table
  let some (_,raw) := obs | throw (IO.userError "shape was rejected")
  let keys := raw.queries.map Query.key
  check (decide (keys = xs)) "lost repeated query"
  check (decide (raw.publication.attempts.map Delivery.Attempt.port = ["first","backup"]))
    "refusal hid a destination"
  check (decide (raw.publication.sent = some [3500,3500,1200])) "lookup binding"
  let missing := fun k => if k == 733 then Reply.missing else table k
  let lost := fun k => if k == 733 then Reply.abort else table k
  let short : List Query := [⟨501,.found 3500⟩,⟨501,.found 3500⟩]
  check (decide ((predict obs q 2 accept).restrict lost = stopped .exhausted short))
    "an unpaid query cannot interrupt"
  check (decide ((predict obs q 3 accept).restrict lost =
    stopped .abort (short ++ [⟨733,.abort⟩]))) "third call must count even on abort"
  check (decide ((predict obs q 3 accept).restrict missing =
    stopped .missing (short ++ [⟨733,.missing⟩]))) "missing key lost to quota exhaustion"
  check ((predict obs q 4 backup).publication.status == some 2 &&
         (predict obs q 5 backup).publication.status == some 4) "last fallback credit"
  let tooMany := probe s p c [[1,2,3,4,5]] [] table (c.quote [5] [])
  check (decide (tooMany = stopped .malformed)) "excessive rows must not query"
  let tooLong := observation s p c [List.replicate 9 0] [] table
  check tooLong.isNone "an out-of-range input must be denied for every grant"
  -- Accepting the first destination hides the change to the backup.
  let other : Ports := ⟨"first",["audit"]⟩
  check (decide (run s p c rs [] q 5 table accept = run s other c rs [] q 5 table accept ∧
    probe s p c rs [] table q ≠ probe s other c rs [] table q)) "hidden backup"
  -- Checking only one credit cannot distinguish consumers after three queries.
  let (_,_,changed) ← script (echo copy "0")
  check (decide (run s p c rs [] q 1 table accept = run s p changed rs [] q 1 table accept ∧
    probe s p c rs [] table q ≠ probe s p changed rs [] table q)) "hidden payload"
  -- A large common grant masks a changed denial.
  let dearer := Delivery.raisePipeline 1 c
  let full := dearer.quote [3] []
  check (decide (probe s p c rs [] table full = probe s p dearer rs [] table full ∧
    probe s p c rs [] table q ≠ probe s p dearer rs [] table q ∧
    obs ≠ observation s p dearer rs [] table)) "hidden gate"
  -- Identical publications can hide a changed order of immutable queries.
  let (_,_,left) ← script (echo "emit out 501; emit out 733;" "1")
  let (_,_,right) ← script (echo "emit out 733; emit out 501;" "1")
  let a := probe s p left rs [] table (left.quote [3] [])
  let b := probe s p right rs [] table (right.quote [3] [])
  check (decide (a.publication = b.publication ∧ a.queries ≠ b.queries)) "hidden order"
  sample dir "echo" s p c xs [] 733

def main : IO Unit := IO.FS.withTempDir fun dir => do
  payment dir
  controls dir
  IO.println "Checked 768 lookup receipt predictions and rejected incomplete probes"
  let result ← try
    IO.Process.output {cmd := "node", args := #["tests/lookup_probe.mjs", dir.toString]}
  catch e =>
    if let .noFileOrDirectory .. := e then
      IO.println "Skipping compiled lookup replay because Node is unavailable"
      return
    throw e
  unless result.exitCode == 0 do throw (IO.userError s!"{result.stdout}{result.stderr}")
  IO.print result.stdout
