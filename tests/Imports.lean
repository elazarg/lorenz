import Lorenz.Portable
import Lorenz.Next
import Lorenz.QuotaNames

open Lorenz Lorenz.Named Lorenz.Store Lorenz.Static

-- Reassociation of a hypothetical unfunded computation is unsafe.
-- If the first allocation fails, saturating its remainder at zero
-- can make a subsequent release look like an extra available cell.
private def acquire : Prog Op Buffer (Buffer × Buffer) :=
  .seq .unit (.second (.prim .newBuffer))

private def returnCell : Prog Op (Buffer × Buffer) Buffer :=
  .seq (.second (.prim .drop)) .ununit

private def ask : Prog Op Buffer (Sum Pending Buffer) := .prim (.reserve 1)

example : ((acquire.seq returnCell).seq ask).history sem observe .empty 0 =
    [.drop .empty, .refused 1 1] := by decide
example : (acquire.seq (returnCell.seq ask)).history sem observe .empty 0 =
    [.drop .empty, .ready 1] := by decide
example : ((acquire.seq returnCell).seq ask).admittedTrace sem observe .empty ⟨30,0,0⟩ =
    none := by rfl
example : ((acquire.seq returnCell).seq ask).admittedTrace sem observe =
    (acquire.seq (returnCell.seq ask)).admittedTrace sem observe :=
  Prog.admittedTrace_assoc Store.valid ..

-- An edit that passed the first balance-only rule. Zero units still need
-- a real owner. In particular a saved word cannot impersonate one.
example (tag : String) (edit : Edit .saved (.quota tag)) : False := by
  have bad := congrArg (fun t => t.owners tag) (edit.same ⟨0⟩)
  simp [Kind.measure,Account.totals,savedSize,quotaSize] at bad

-- Both values occupy two cells, but spare capacity can fund a later
-- append. An edit cannot obtain it by relabelling two saved words.
example (edit : Edit (.pair .saved .saved) .buffer) : False := by
  let v : Saved × Saved := (⟨0⟩,⟨0⟩)
  have storage := congrArg Account.Totals.cells (edit.same v)
  have cap := congrArg Account.Totals.capacity (edit.same v)
  simp [Account.totals,Kind.measure,bufferSize,pair,savedSize,Buffer.cells] at storage cap
  omega

-- Unreachable grants and returns do not belong in procedure implementations.
private def fake : Prog Op Unit Unit :=
  .seq (.prim (.grant "Unexpected" 0)) (.prim (.settle "Unexpected"))

example : (Prog.loop 0 fake).internal = false := rfl
example : (Prog.branch .skip (.call fake)).internal = false := rfl

example : Grant.checkLimits [⟨"R","first",3⟩,⟨"R","second",3⟩] [("R",5)] =
    .error "quota 'R' requests 6, caller allows 5" := by rfl

-- A standalone procedure can be applied to an arbitrary natural
-- balance in Lean. At 2^32 a word read requests zero.
private def oversized : Quota "A" := ⟨2^32⟩
example : oversized.split (BitVec.ofNat 32 oversized.balance).toNat =
    .inl (oversized,⟨0⟩) := by decide +kernel

example {root : Modules.Project} (p : Parsed root) (bindings : Providers) (s : Nat) :
    ⟨.quota "A",oversized⟩ ∉ (p.block.link bindings).history sem ownerInputs () s := by
  intro seen
  have : (BitVec.ofNat 32 oversized.balance).toNat = oversized.balance :=
    p.balance_words bindings s seen
  exact (by decide +kernel : (BitVec.ofNat 32 oversized.balance).toNat ≠ oversized.balance) this

-- The quota is behind another quota and an array in this environment.
private def fields : Fields := [("v",.quota "B"), ("out",.buffer), ("q",.quota "A")]
example {root : Modules.Project} (p : Parsed root) (bindings : Providers) (s : Nat)
    (v : Value fields)
    (seen : ⟨layout fields,v⟩ ∈ (p.block.link bindings).history sem ownerInputs () s) :
    v.2.2.1.split (env fields v "q.balance").toNat = .inl (⟨0⟩,v.2.2.1) := by
  have h : HasQuota "q" v.2.2.1 fields v := by
    exact .later (by decide) (.later (by decide) .here)
  exact p.split_balance bindings s h seen

-- A final sum is too weak. Reject an unfunded movement even if later
-- transfers would balance it. Tags outside this account are irrelevant.
private def transfers (ms : List Movement) : List Event :=
  ms.map (Event.quota "R")

private def replay (ms : List Movement) :=
  Demand.replay (Ledger.gates Ledger.programGate "R" (transfers ms)) 0

example : replay [.grant 5, .split 2, .spend 1, .merge 1, .settle 4] = some 0 := by decide
example : replay [.grant 5, .spend 1, .short 6 2, .settle 4] = some 0 := by decide
example : replay [.grant 5, .spend 1, .short 6 1, .settle 4] = none := by decide
example : replay [.grant 5, .spend 1, .split 5, .settle 4] = none := by decide
example : replay [.grant 5, .spend 1, .merge 5, .settle 4] = none := by decide
example : replay [.spend 1, .grant 5, .settle 4] = none := by decide

-- Even under a branch and a sequence, a real direct call cannot be
-- discharged with the empty specification from the project review.
example (p : Procedure) :
    ¬ CoversCalls (Block.seq (.branch p.invoke p.invoke) .skip) [] := by
  intro h
  have absent := h _ (.inl (.inr rfl))
  exact List.not_mem_nil absent

example (p : Procedure) : CoversCalls p.invoke [p] := by
  intro c site
  cases site
  exact List.mem_cons_self

-- An opaque supplier returns an array. The client must pay for dropping
-- whatever was returned. It never sees the contents or allocation policy.
private def supplier : Signature :=
  ⟨"make",[],[("a",.buffer)],⟨4,⟨.lit 30,⟨15,0⟩,⟨1,0⟩⟩,[],.zero⟩,[]⟩

private def client {api : List Signature} (pub : supplier ∈ api) : Prog (Import api) Unit Unit :=
  .seq (.prim (.invoke supplier pub))
    (.seq (.first (.prim (.localOp (i := .buffer) (j := .unit) .drop))) .ununit)

private def promise : Contract Unit Unit :=
  ⟨fun _ _ => True,fun _ _ r => r.2.Fits ⟨31,15,1⟩ ∧ r.2.cells.net = 0 ∧ r.2.frames.net = 0⟩

private theorem verified {api : List Signature} (pub : supplier ∈ api) :
    (client pub).Verified Import.rules promise := by
  intro a s _
  refine ⟨trivial,?_⟩
  rintro ⟨⟨b,u⟩,work⟩ h
  refine ⟨trivial,?_⟩
  rintro r hr
  change r = sem Op.drop b _ at hr
  subst r
  simp only [Import.rules,Signature.contract,supplier,Bill.budget,Bill.growAt,Width.eval_zero,Loan.Bound.eval,Usage.Fits,layout,
    Kind.measure,pair,unitSize,bufferSize,Balanced,Usage.Valid,Demand.Valid] at h
  simp only [Prog.transform, promise, Prog.follow, sem, release, Usage.Fits, Usage.seq, Usage.zero,
    Demand.seq,Demand.ofGate,Demand.zero]
  omega

-- A successful source comparison discharges every supplier-side obligation.
example (impl spec : List Procedure) (pub : supplier ∈ spec.map Procedure.signature)
    (ok : conforms impl spec = true) :
    promise.Models (((client pub).link (Import.table (Import.resolve impl spec ok))).run sem) :=
  Import.substitute (verified pub) ok

private def probe (src : String) : Except String Nat := do
  let ts ← Scalar.lex src
  match procedures {} ts with
  | .error e => throw e
  | .ok (ps,[]) =>
    if h : ps.any supplier.accepts = true then
      let a := supplier.resolve ps h
      let r := (a.code.run sem () 15)
      return r.1.1.data.length
    throw "contract mismatch"
  | _ => throw "expected procedure library"

-- Compile a client once. Only replace the grandchild procedure, leaving
-- the same already elaborated client and middle procedure in place.
private def sources (path : String) (src : Option String := none) : IO (List Modules.SourceFile) := do
  if let some text := src then
    let tokens ← IO.ofExcept (Scalar.lex text)
    return [{path := path, imports := [], tokens}]
  IO.ofExcept (← Modules.graph path)

private def exerciseLink : IO Unit := do
  let provider (n : Nat) := "proc put(array a) { push a " ++ toString n ++ "; }"
  let .ok base := Modules.elaborate (← sources "base.lorlib" (some (provider 7)))
    | throw (IO.userError "cannot elaborate base")
  let .ok next := Modules.elaborate (← sources "next.lorlib" (some (provider 42)))
    | throw (IO.userError "cannot elaborate next")
  unless conforms next.procs base.procs do throw (IO.userError "incompatible prices")
  let .ok root := Modules.elaborate (← sources "client.lor" (some (provider 7 ++ "
    proc middle(array a) { call put(a); }
    pool { array a; call middle(a); drop a; }")))
    | throw (IO.userError "cannot elaborate root")
  let .ok parsed := parsePool root | throw (IO.userError "bad client")
  let p := parsed.block
  let u := p.portableQuote
  let b : Budget := ⟨u.steps.peak, u.cells.peak, u.frames.peak⟩
  for (env, want) in [(Providers.original, 7), (Providers.select next.procs, 42)] do
    let q := p.link env
    unless p.portableCheck b && (q.admit sem () b).isSome do
      throw (IO.userError "portable budget did not admit replacement")
    unless (drops q b.cells).map (·.data) == [[want]] do
      throw (IO.userError "missing transitive substitution")

  let .ok old := Modules.elaborate (← sources "examples/batch/offsets-first.lorlib")
    | throw (IO.userError "cannot elaborate old")
  let .ok swapped := Modules.elaborate (← sources "examples/batch/records-first.lorlib")
    | throw (IO.userError "cannot elaborate swapped")
  unless conforms swapped.procs old.procs do throw (IO.userError "incompatible batch prices")
  let .ok batch := Modules.elaborate (← sources "examples/batch/retry.lor")
    | throw (IO.userError "cannot elaborate batch")
  let .ok retry := parsePool batch | throw (IO.userError "bad batch client")
  let body := retry.block
  let linked := body.link (Providers.select swapped.procs)
  unless (drops body.code 5).map (·.data) == [[],[42,42]] &&
      (drops linked 5).map (·.data) == [[],[]] do
    throw (IO.userError "expected a delivery difference at five cells")

-- Only the environment changes. The original parsed program and public
-- flow facts stay fixed, including when the implementation spends zero.
private def exerciseQuotas : IO Unit := do
  let .ok root := Modules.elaborate (← sources "examples/quotas/delegate.lor")
    | throw (IO.userError "failed to load root")
  let .ok idle := Modules.elaborate (← sources "examples/quotas/idle.lorlib")
    | throw (IO.userError "failed to load idle")
  let .ok p := parsePool root
    | throw (IO.userError "failed to load p")
  unless conforms idle.procs root.procs do throw (IO.userError "incompatible quota supplier")
  unless p.pool.ranges == [("Calls",⟨0,2⟩)] do throw (IO.userError "leaked private debit")
  IO.ofExcept (Grant.checkLimits p.pool.grants [("Calls",5)])
  for (env,paid) in [(Providers.original,1),(Providers.select idle.procs,0)] do
    let code := p.block.link env
    for cells in [3,4,100] do
      let es := events code cells
      let caller := Ledger.gates Ledger.callerGate "Calls" es
      unless Demand.replay caller 4 == none && Demand.replay caller 9 == some (9 - paid) &&
          Demand.replay (Ledger.gates Ledger.programGate "Calls" es) 0 == some 0 do
        throw (IO.userError "incorrect funding under substitution")
      unless (code.admit sem () ⟨11,cells,1⟩).isSome && spending code cells == [("Calls",paid)] &&
          Ledger.total Ledger.returned "Calls" es == 5 - paid do
        throw (IO.userError "wrong linked spending or return")
  let .ok line := Modules.elaborate (← sources "examples/stock/line.lor")
    | throw (IO.userError "failed to load line")
  let .ok alt := Modules.elaborate (← sources "examples/stock/chips-first.lorlib")
    | throw (IO.userError "failed to load alt")
  let .ok client := parsePool line
    | throw (IO.userError "failed to load client")
  let expected := [("Boards",2),("Chips",4)]
  let goals := expected.map fun (t,n) => (t,SpendRange.exact n)
  unless conforms alt.procs line.procs && coversSpending client.pool.ranges goals do
    throw (IO.userError "expected a precise portable kit contract")
  for (env,work) in [(Providers.original,67),(Providers.select alt.procs,59)] do
    let code := client.block.link env
    let some (_,u) := code.admit sem () ⟨78,21,1⟩ | throw (IO.userError "denied portable budget")
    unless u.steps.peak == work && spending code 21 == expected &&
        (drops code 21).map (·.data) == [[1,1,0,0,1,1]] do
      throw (IO.userError "stock provider did not preserve the receipt")

-- An actual handoff through an exported interface. Supply an arbitrary
-- provider with an accepted signature, and ask only for the public quote.
private def exerciseNext : IO Unit := do
  let .ok lib := Modules.elaborate (← sources "examples/lib/drain.lorlib")
    | throw (IO.userError "cannot load Drain")
  let owner := Kind.sealed "Drain" .buffer
  for action in [Method.resume, Method.cancel] do
    let contract ← IO.ofExcept (nextContract lib.types lib.procs owner action)
    let handle : owner.denote := Buffer.ofList [10,20,30]
    let args : contract.Words := Vector.replicate _ 0
    let b := contract.budget handle
    if h : lib.procs.any contract.signature.accepts then
      let provider := contract.signature.resolve lib.procs h
      let some (_, receipt) := contract.dispatch provider handle args b
        | throw (IO.userError "method refused its own quote")
      unless decide (receipt.Fits b) && receipt.frames.net == 0 do
        throw (IO.userError "unexpected handle receipt")
      let ok := ((contract.test b).code.run sem handle 0).1
      let short := ((contract.test {b with frames := 0}).code.run sem handle 0).1
      unless ok.isLeft && short.isRight do throw (IO.userError "incorrect fit branch")
    else throw (IO.userError "method does not satisfy its published signature")

def main : IO Unit := do
  exerciseNext
  exerciseLink
  exerciseQuotas
  for (body,length) in [("array a;",0), ("array a; push a 8; push a 3;",2)] do
    let n ← IO.ofExcept (probe ("proc make() returns (array a) { " ++ body ++ " }"))
    unless n == length do throw (IO.userError "wrong implementation")
  let .error "contract mismatch" := probe "proc make() returns (array a) { array a; repeat 5 { push a 0; } }"
    | throw (IO.userError "accepted excessive growth")
  IO.println "Open procedure imports and client substitution passed."
