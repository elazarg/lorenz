import Lorenz
import Lorenz.Demo

open Lorenz

-- Each pass can append up to the entry size. A second pass sees the
-- larger owner, up to the fixed limit on each request.
private def doubleWidth : Static.Width := ⟨4096,1,0⟩
example : (doubleWidth.times 0 2).eval 7 = 21 := by decide
example : (doubleWidth.seq doubleWidth 3).eval 7 = 24 := by decide
example : (doubleWidth.times 0 2).eval 4096 = 8192 := by decide
example : (doubleWidth.times 0 2).eval 0 = 0 := by decide
example : ((doubleWidth.times 0 2).fits ⟨8192,2,0⟩) = false := by decide

-- A checked index needs a live bound even for a hand-built loan.
example : (Loan.Block.seq (.act (.assign "i" (.lit 10)))
    (.act (.load "x" .target (.checked "i")))).indexOK [] = false := by decide

-- The refund exceeds the first gate. An unsigned debit loses this case.
example : (Demand.ofGate 2 5).seq (.ofGate 4 0) = ⟨2, 1⟩ := by decide
example : (Demand.ofGate 10 3).seq (.ofGate 5 0) = ⟨12, 12⟩ := by decide

-- Both paths return the same observation. One sets the peak and
-- the other sets the least refund. No single path witnesses both.
private def refunds : List (Bool × Demand) :=
  [(true, .ofGate 9 15), (true, .ofGate 2 4)]
private def combined : List (Bool × Demand) := [(true, .ofGate 9 11)]
example : ∀ k, Demand.requiredFor combined k ≤ Demand.requiredFor refunds k := by
  apply (Demand.requiredFor_le_iff (by simp [combined, Demand.valid_ofGate])).mpr
  simp [combined, refunds, Demand.requiredFor, Demand.required, Demand.seq, Demand.ofGate]
example : Demand.requiredFor refunds (fun _ => 12) = 10 := by decide
-- Even a zero-cost path changes the guarantee if it adds a new result.
example : Demand.requiredFor refunds (fun b => if b then 0 else 10) = 9 ∧
    Demand.requiredFor ((false, .zero) :: refunds) (fun b => if b then 0 else 10) = 10 := by
  decide

-- The same request is refused in a small pool and accepted in a larger one.
-- In either case the full copying gate is necessary.
example : (Buffer.ofList [1, 2]).reserveUsage 1 3 =
    ⟨.ofGate 5 3, .zero, .zero⟩ := by decide
example : (Buffer.ofList [1, 2]).reserveUsage 1 4 =
    ⟨.ofGate 5 0, .ofGate 4 2, .zero⟩ := by decide

-- A search that stops before the next change certifies just the prefix.
private def cutoff : Bool :=
  match Verify.sweep (SampleLog.pool SampleLog.buffered) ⟨33, 2, .first [41,52], []⟩ 7 0 with
  | .error (.unknown 7) => true
  | _ => false

example : cutoff = true := by decide +kernel

-- The whole interval 7..9 needs one probe, then the tail starts at 10.
private def threshold : Bool :=
  match Verify.sweep (SampleLog.pool SampleLog.buffered) ⟨33, 2, .first [41,52], []⟩ 7 1 with
  | .ok 10 => true
  | _ => false

example : threshold = true := by decide +kernel

private def assertProgram (args : List String) (expected : String) : IO Unit :=
  match Demo.dispatch args with
  | .ok r => unless r == expected do
    throw (IO.userError s!"{args} produced {r}, expected {expected}")
  | .error e => throw (IO.userError e)

def main : IO Unit := do
  assertProgram ["codec", "encode", "8", "11,15"]
    "grant=19 work=19 cells=0 frames=1 first=[3,4] second=[]"
  assertProgram ["codec", "decode", "8", "3,4"]
    "grant=15 work=15 cells=0 frames=1 first=[11,15] second=[]"
  assertProgram ["booking"] "grant=34 work=34 cells=4 frames=3 first=[9,8] second=[]"
  for file in ["LibraryLaws", "ProofCases", "Grants"] do
    let report ← IO.Process.output {cmd := "lean", args := #[s!"examples/{file}.lean"]}
    unless report.exitCode == 0 do
      throw (IO.userError s!"{file} example failed\n{report.stdout}{report.stderr}")
  for file in ["Gates", "Cut", "Owner", "Timing", "Plugin", "Wasm", "WasmPrefix", "WasmWrapper", "WasmDirect", "Affine", "Algebra", "CompilerProof", "GpuModel", "GpuElf", "GpuNative", "GpuProof", "Scalar", "Loan", "Transition", "Search", "Stream", "StreamIdentity", "Fusion", "LookupProbe", "Meter", "Amounts", "Measures", "Modules", "Replace", "Imports", "Proof"] do
    let result ← IO.Process.output {cmd := "lean", args := #["--run", s!"tests/{file}.lean"]}
    IO.print result.stdout
    IO.eprint result.stderr
    unless result.exitCode == 0 do throw (IO.userError s!"{file} tests failed")
  for file in ["embedded.py", "source.py", "contracts.py", "owners.py", "owner_compile.py", "owner_host.py",
      "owner_transform.py", "owner_transform_host.py", "owner_stream.py", "owner_stream_host.py",
      "owner_swap.py", "owner_swap_host.py", "owner_resume.py", "owner_resume_host.py",
      "owner_extend.py", "owner_extend_host.py", "owner_handoff.py", "owner_contents.py",
      "library.py", "insert.py", "stack.py",
      "extents.py", "drain.py", "duet.py", "named.py", "log.py", "pop.py", "graph.py",
      "profile.py", "quotas.py", "portable_outputs.py", "debits.py", "growth.py", "plugins.py",
      "plugin_csv.py", "plugin_records.py", "plugin_width.py", "plugin_readers.py", "plugin_lookup.py",
      "plugin_search.py", "plugin_chain.py", "plugin_quote.py", "plugin_table.py", "plugin_accept.py", "plugin_traversal.py",
      "plugin_varint.py", "plugin_byte_input_host.py",
      "plugin_repeat.py", "repeat_rows.py", "plugin_scans.py", "plugin_visits.py", "plugin_update.py", "plugin_files.py",
      "plugin_packed.py", "plugin_packed_host.py", "plugin_delta.py", "plugin_topk.py", "plugin_cap.py",
      "plugin_same.py", "plugin_bit_conditions.py", "plugin_rename.py", "plugin_ranges.py",
      "plugin_polarity.py", "plugin_observable.py", "plugin_fusion.py", "plugin_fit.py", "booking.py", "plugin_pipeline.py", "plugin_routes.py", "plugin_queries.py", "plugin_caps.py", "plugin_telemetry.py", "plugin_infer.py",
      "plugin_frequencies.py", "plugin_choice.py", "plugin_objective.py",
      "plugin_handoff.py", "plugin_cascade.py", "plugin_alarms.py",
      "plugin_ports.py", "plugin_ports_host.py", "plugin_ports_meter.py",
      "plugin_values.py", "plugin_rows.py", "plugin_rgba.py", "plugin_price.py", "plugin_value_host.py", "plugin_value_meter.py",
      "branches.py", "iteration.py", "stock.py", "scalar_review.py", "loan_review.py", "quote_review.py", "request_price.py", "width.py", "review.py", "project_review.py", "laws.py", "comptime.py", "gpu.py", "wasm.py", "wasm_limits.py", "deployment.py", "receipt_budget.py", "feedback.py"] do
    runScript s!"tests/{file}"
  for file in ["check.py", "replay.py"] do
    runScript s!"experiments/review/owners/{file}"
  runScript "experiments/review/batch/run.py"
where
  runScript (file : String) : IO Unit := do
    let result ← IO.Process.output {cmd := "python3", args := #["-B", file]}
    IO.print result.stdout
    IO.eprint result.stderr
    unless result.exitCode == 0 do throw (IO.userError s!"{file} failed")
