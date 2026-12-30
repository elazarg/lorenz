import Lorenz
import Lorenz.Demo
import Lorenz.Growth
import Lorenz.Plugin.Command
import Lorenz.Owner.Relink
import Lorenz.Plugin.Lookup.Relink
import Lorenz.Plugin.Fit
import Lorenz.Wasm.Command
import Lorenz.Wasm.Source
import Lorenz.Gpu.Command

open Lorenz

private def usage : String := String.intercalate "\n" [
  "lorenz check FILE                          verify a declared header and show a static estimate",
  "lorenz check FILE STEPS CELLS FRAMES       also require the static estimate to fit",
  "lorenz interface LIBRARY [--resources]     show public signatures, prices and guarantees",
  "                                           optionally include storage and quota names of sealed types",
  "lorenz check FILE --against LIBRARY        check signatures, prices and declared facts",
  "lorenz portable FILE [STEPS CELLS FRAMES]  cover all conforming procedure providers",
  "lorenz portable FILE --header              prove the entire pool header for every provider",
  "lorenz relink CLIENT OLD NEW [--fit] [--same]  check a replacement and replay client promises",
  "Repeat --replace OLD NEW on plugin and --owner commands to check provider swaps in order.",
  "Add --fit on plugins to prove the old prices against each new stream body and retain the gates.",
  "Add --same to prove matching admission and offers for every swap.",
  "lorenz comptime FILE                       show staged values and interpreter steps",
  "lorenz next FILE HANDLE N                  quote resume and cancel at handle size N",
  "lorenz price FILE FN N                     quote a library function at length N",
  "lorenz growth FILE FN [--fixed ARRAY N]... [--at N]   classify public and expanded prices",
  "lorenz require FILE STEPS FRAMES [FIRST_PREFIX_CSV | --drops CSV ...]",
  "                                           find the least sufficient storage",
  "lorenz explore FILE MIN_CELLS              find exact funding across all larger pools",
  "lorenz compare LEFT RIGHT MIN_CELLS        compare releases, publications and spending",
  "lorenz funding FILE [CELLS]                compute draw and per-quota peak and net",
  "lorenz run FILE [STEPS CELLS FRAMES]       check each gate on one concrete path",
  "lorenz trace FILE [STEPS CELLS FRAMES]     show reservations, quota transfers and drops",
  "lorenz run FILE CSV STEPS CELLS FRAMES CALLS [WORD ...] [--refuse]   run a plugin",
  "lorenz trace FILE CSV STEPS CELLS FRAMES CALLS [WORD ...] [--refuse]   include work and Wasm costs",
  "Use --decline PORT,PORT to simulate refusals at specific publication destinations.",
  "Use --lookup KEY=VALUE,... for a lookup table. Unlisted keys are missing.",
  "For plugin run and trace, replace CSV with --bytes PATH or --u32le PATH (little-endian words).",
  "For single-stage plugin traces, choose --packed or --byte-input to build that layout.",
  "Alternatively, put --wasm MODULE before the plugin inputs to trace those checked bytes.",
  "Use --reader CSV for additional CSVs. For files, mix --reader-bytes PATH and --reader-u32le PATH.",
  "Give readers and words in stage order. Omit the first reader of each stage after the first.",
  "lorenz price FILE N [N ...] [--words CSV]   quote a plugin at these lengths and optional word values",
  "lorenz verify FILE STEPS MIN_CELLS FRAMES [FIRST_PREFIX_CSV]",
  "lorenz verify FILE STEPS MIN_CELLS FRAMES --drops [CSV ...]",
  "                                           check every drop in every larger pool",
  "Use --drops [CSV ...] or --suffix CSV ... on portable, verify and require.",
  "Use --published [CSV ...] for all and only the arrays marked by publish.",
  "A suffix matches whole releases in order, allowing earlier private drops.",
  "Add --spends TAG=N,TAG=LOW..HIGH to verify, require or portable for spending bounds.",
  "Portable reports header spending separately. Use --spends to require a proof.",
  "Add --allow TAG=N,TAG=N to a pool command to cap grants. Use --allow - for none.",
  "lorenz gpu FILE FN [--inspect|--certify IMAGE.hsaco [--profile FILE]]  check a GPU map budget",
  "lorenz target FILE [OPTIONS]               compare validated WebAssembly budgets",
  "lorenz compile FILE NEW.wasm [OPTIONS]     write a checked standalone WebAssembly module",
  "lorenz certify FILE MODULE.wasm [CAPS]     check bytes independently against the source",
  "For certify, use - in place of MODULE.wasm to read the bytes from standard input.",
  "Use --owner PROC --upto MAX_INPUT to compile a procedure on one or two dense arrays.",
  "Add --resume MAX_SPARE for an owner with spare capacity.",
  "For --resume, give --words CSV as fuel,space,depth,spare followed by procedure arguments.",
  "Single-stage plugins accept --byte-input for byte readers with word output,",
  "or --packed for byte readers and checked byte outputs.",
  "Use --min COST or --baseline when generating code. Cap any cost with --COST N.",
  "Use --from-header to deny storage below a named pool's cell minimum and keep all other decisions.",
  "Add --candidate FILE.wasm up to eight times to submit extra implementations.",
  "Target costs are ops, bytes, stack, control, locals and pages.",
  "With --word, use --sweep PARAM COUNT to quote one call at each value 0 through COUNT-1.",
  "Use --min request-ops or --request-ops N with --lengths or --sweep to minimize or cap the request.",
  "For plugins, --lengths CSV quotes guest work at those lengths. --request-ops N checks that bound.",
  "Add --words CSV to specialize a request to the actual word arguments in stage order.",
  "With certify --lengths, add --quote-json to return source and guest bounds as JSON.",
  "For one reader, certify --lengths N --quote-table covers every length from 0 to N.",
  "For pools, --receipt-bytes N caps bytes read by the host per result, including its header.",
  "Use --word FN for a visible word helper and --result N for a result ceiling.",
  "Add --suggest to --word or gpu --certify to recover checked source clauses.",
  "lorenz demo --help                         list the reference demonstrations",
  "Use '-' for an empty CSV. Supply decimal 32-bit words, up to 4096 per array.",
  "Proofs, assumptions and limits for these commands are in docs/Verification.md."]

private def readBudget : List String → Except String Budget
  | [steps, cells, frames] => do
    return ⟨← CLI.natural "step count" steps, ← CLI.natural "cell count" cells,
      ← CLI.natural "frame count" frames⟩
  | _ => .error usage

private def event : Store.Event → String
  | .quota tag movement => "quota " ++ tag ++ " " ++ match movement with
    | .grant n => s!"grant {n}"
    | .split n => s!"split {n}"
    | .short n gap => s!"split {n} -> refused (short by {gap})"
    | .merge n => s!"merge {n}"
    | .spend n => s!"spend {n}"
    | .settle n => s!"return {n}"
  | .ready width => s!"reserve {width} -> ready"
  | .refused width gap => s!"reserve {width} -> refused (short by {gap})"
  | .drop b => s!"drop length={b.data.length} capacity={b.cap} words={CLI.words b}"
  | .publish b => s!"publish length={b.data.length} capacity={b.cap} words={CLI.words b}"

private def showDrops (buffers : List Buffer) :=
  "[" ++ String.intercalate "," (buffers.map CLI.words) ++ "]"

private def describeGoal (observation : Verify.Observation) :=
  match observation with
  | .any => ""
  | .exact arrays => s!" drops={showDrops (arrays.map Buffer.ofList)}"
  | .published arrays => s!" published={showDrops (arrays.map Buffer.ofList)}"
  | .suffix arrays => s!" suffix={showDrops (arrays.map Buffer.ofList)}"
  | .first words => s!" first_prefix={CLI.words (.ofList words)}"

private def showAmounts [ToString α] (xs : List (String × α)) : String :=
  String.intercalate "," (xs.map fun (tag,n) => s!"{tag}={n}")

private def showSpending [ToString α] (xs : List (String × α)) : String :=
  if xs.isEmpty then "" else s!" spends=[{showAmounts xs}]"

private def reportOutputs (r : Profile.Row) (includeEmpty := false) :=
  let audit := s!"drops={showDrops (r.outputs.map Buffer.ofList)}"
  let visible := if !includeEmpty && r.published.isEmpty then ""
    else s!" published={showDrops (r.published.map Buffer.ofList)}"
  audit ++ visible ++ showSpending r.spent

private def describeClaim (g : Verify.Goal) := describeGoal g.observation ++ showSpending g.spends

private def missingPublications (o : Verify.Observation) (empty : Bool) : String :=
  match o with
  | .published (_ :: _) =>
    if empty then "\nOnly 'publish a;' contributes to publishes and --published. " ++
      "'drop a;' records a release for delivers and --drops."
    else ""
  | _ => ""

private def explainFailure (g : Verify.Goal) (start : Nat) (why : Verify.Failure) : String :=
  match why with
  | .denied cells why => s!"at {cells} cells, {CLI.explain why}"
  | .mismatch cells bs costs =>
    let got := match g.observation with
      | .exact _ | .suffix _ => "drops=" ++ showDrops bs
      | .published _ => "published=" ++ showDrops bs
      | .first _ => bs.head?.elim "no drop" (fun buf => s!"first drop {CLI.words buf}")
      | .any => ""
    let paid := if costs.isEmpty && !g.spends.isEmpty then " spends=[]" else showSpending costs
    s!"at {cells} cells, expected{describeClaim g}, observed {(got ++ paid).trimAsciiStart}" ++
      missingPublications g.observation bs.isEmpty
  | .unknown last =>
    s!"inconclusive after checking {start}..{last} cells, each run had a refusal"

private def observe : List String → Except String Verify.Observation
  | [] => pure .any
  | "--drops" :: csv => do return .exact ((← csv.mapM CLI.parseArray).map Buffer.data)
  | "--published" :: csv => do return .published ((← csv.mapM CLI.parseArray).map Buffer.data)
  | ["--suffix"] => throw "expected at least one array after --suffix"
  | "--suffix" :: csv => do return .suffix ((← csv.mapM CLI.parseArray).map Buffer.data)
  | [csv] => do return .first (← CLI.parseArray csv).data
  | _ => throw usage

private abbrev Limits := Option Store.Spending

private def wordAmount (s : String) : Except String Nat := do
  return (← CLI.parseWord s).toNat

private def spendRange (s : String) : Except String Store.SpendRange := do
  match s.splitOn ".." with
  | [n] => return .exact (← wordAmount n)
  | [lo,hi] => Store.SpendRange.between (← wordAmount lo) (← wordAmount hi)
  | _ => throw "expected an amount or LOW..HIGH"

private def readAmounts {α : Type} (read : String → Except String α)
    (flag csv : String) : Except String (List (String × α)) := do
  if flag == "--allow" && csv == "-" then return []
  let fields := csv.splitOn ","
  if fields.length > 64 then throw s!"more than 64 entries in {flag}"
  let mut xs := []
  for field in fields do
    let [tag,n] := field.splitOn "=" | throw s!"expected {flag} TAG=N,TAG=N"
    unless Scalar.isName tag do throw s!"invalid quota name '{tag}'"
    if (xs.lookup tag).isSome then throw s!"duplicate {flag} entry for '{tag}'"
    xs := (tag,← read n) :: xs
  return xs.reverse

private def quotaOption {α : Type} (flag : String) (read : String → Except String α)
    (args : List String) : Except String (List String × Option (List (String × α))) := do
  let (before,after) := args.span (· != flag)
  if after.isEmpty then return (args,none)
  let _ :: csv :: more := after | throw s!"expected {flag} TAG=N,TAG=N"
  if more.contains flag then throw s!"duplicate {flag}"
  return (before ++ more,some (← readAmounts read flag csv))

private def spendingArgs (args : List String) : Except String (List String × Store.SpendingGoals) := do
  let (rest,asked) ← quotaOption "--spends" spendRange args
  return (rest,asked.getD [])

private def readGoal (steps frames : Nat) (args : List String) : Except String Verify.Goal := do
  let (words,amounts) ← spendingArgs args
  return ⟨steps,frames,← observe words,amounts⟩

private def certifyGoal (p : Verify.Program) (g : Verify.Goal) (start : Nat) :
    Except String { _msg : String // ∀ n ≥ start, Verify.Holds p g n } :=
  match Evaluate.verify p g start with
  | .ok endpoint =>
    let msg := s!"verified steps={g.steps} cells>={start} frames={g.frames} " ++
      s!"stable_from={endpoint.val}{describeClaim g}"
    .ok ⟨msg, Verify.sweep_sound endpoint.property⟩
  | .error (.inl msg) => .error msg
  | .error (.inr why) => .error (explainFailure g start why)

private def checkGoal (p : Verify.Program) (g : Verify.Goal) (start : Nat) : Except String String :=
  (certifyGoal p g start).map Subtype.val

private def verify (p : Verify.Program) (args : List String) : Except String String := do
  let b ← readBudget (args.take 3)
  checkGoal p (← readGoal b.steps b.frames (args.drop 3)) b.cells

private def makeTable (p : Verify.Program) (n : Nat) : Except String (List Profile.Row) := do
  return (← Evaluate.table p n).val

private def storage (p : Verify.Program) (args : List String) : Except String String := do
  let draw :: frames :: target := args | throw usage
  let goal ← readGoal (← CLI.natural "step count" draw) (← CLI.natural "frame count" frames) target
  let rows ← makeTable p 0
  let some n := Profile.required goal rows | do
    let some last := rows.getLast? | throw "empty profile"
    let results := reportOutputs last (goal.observation.channel == Store.Channel.published)
    throw (s!"no sufficient minimum storage, cells>={last.start} need draw={last.charge.steps.peak} " ++
      s!"frames={last.charge.frames.peak} and produce {results} when funded")
  return s!"minimum cells={n} for all larger pools steps={goal.steps} frames={goal.frames}" ++
    describeClaim goal

private def beforeDrops (s : String) := !["--drops", "--published", "--suffix"].contains s

/-- Keep examples short and distinguish an empty array from no arrays. -/
private def outputQuery (flag : String) (ys : List (List Store.Word)) : String :=
  if ys.length > 4 || ys.any (·.length > 8) then flag ++ " with the same arrays"
  else
    let csv := ys.map fun xs =>
      if xs.isEmpty then "-" else String.intercalate "," (xs.map fun w => toString w.toNat)
    "'" ++ String.intercalate " " (flag :: csv) ++ "'"

/-- An incomplete history may also come from unknown words or an analysis
limit. Never infer the presence of private drops from incompleteness.
Check alternative observations across all exits before offering them. -/
private def outputDetail (block : Named.Program) (o : Verify.Observation)
    (exits : List Static.Output) (r : Static.Output) : String := Id.run do
  let isPublic := o.channel == Store.Channel.published
  let label := if r.complete then (if isPublic then "published" else "drops")
    else if isPublic then "known final publications" else "known suffix"
  let shown := s!"\none symbolic exit has {label}={showDrops (r.arrays.map Buffer.ofList)}"
  let detail := if r.complete then shown ++ missingPublications o r.arrays.isEmpty else
    let what := if isPublic then "publications" else "releases"
    if r.arrays.isEmpty then s!"\none symbolic exit leaves the list of {what} or its contents unknown"
    else shown ++ s!"\nearlier {what} or their contents are unknown"
  match o with
  | .exact ys =>
    let mut msg := detail
    if !r.complete && r.arrays == ys then
      msg := msg ++ "\ndelivers and --drops count every array released by drop or publish. " ++
        "For example, a replacement procedure may drop private arrays."
    -- Header arrays may exceed the CLI's CSV limit.
    if ys.isEmpty || ys.any (·.length > 4096) then return msg
    if exits.all (·.proves (.suffix ys)) then
      msg := msg ++ s!"\nFor the final releases alone, this budget proves {outputQuery "--suffix" ys}."
    if block.provesAtQuote (.published ys) then
      msg := msg ++ "\nFor the arrays marked by publish, this budget proves " ++
        s!"{outputQuery "--published" ys}."
    return msg
  | .suffix ys =>
    if let (some want, some last) := (ys.getLast?, r.arrays.getLast?) then
      if want != last && want.isSuffixOf last then
        return detail ++ "\n--suffix matches whole arrays. Commas separate words and spaces separate arrays."
    return detail
  | _ => return detail

private def portableResult (block : Named.Program) (o : Verify.Observation) :
    Except String { _msg : String // block.provesAtQuote o = true } := do
  if h : o = .any then
    return ⟨"", by
      subst o
      exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mpr (fun _ _ => rfl)))⟩
  if ok : block.provesAtQuote o = true then
    return ⟨s!"\nportable{describeGoal o} proved",ok⟩
  let exits := block.fundedOutputs o.channel
  let detail := match exits.find? (fun x => !(x.proves o)) with
    | none => ""
    | some r => outputDetail block o exits r
  throw s!"cannot prove{describeGoal o} across procedure changes{detail}"

private def estimate (u : Usage) :=
  s!"steps<={u.steps.peak} cells<={u.cells.peak} frames<={u.frames.peak}"

private def exceeds (which : String) (u : Usage) (b : Budget) :=
  let reason := if u.steps.peak > b.steps then s!"step limit {b.steps}"
    else if u.cells.peak > b.cells then s!"cell limit {b.cells}"
    else s!"frame limit {b.frames}"
  s!"{which} estimate exceeds {reason}\n{estimate u}"

private def evalBlock (mode : String) (block : Static.Block Static.unitSize Static.unitSize)
    (args : List String) (grants : List Named.Grant := []) :
    Except String String := do
  if mode == "next" then throw "next requires a named resumable type"
  if mode == "check" || mode == "portable" then
    let portable := mode == "portable"
    let (args,outputs) := if portable then args.span beforeDrops else (args,[])
    let u := if portable then block.portableQuote else block.quote
    if !args.isEmpty then
      let b ← readBudget args
      unless (if portable then block.portableCheck b else block.check b) do
        throw (exceeds (if portable then "portable" else "static") u b)
    if portable then
      let result ← portableResult block (← observe outputs)
      return estimate u ++ "\nportable admission across procedure changes" ++ result.val
    return estimate u
  if mode == "funding" then
    let [cells] := args | throw usage
    let n ← CLI.natural "cell count" cells
    let r ← Evaluate.funding block.code n
    let u := r.out.2
    let cost := s!"minimum draw={u.steps.peak} work={u.steps.net} cells={u.cells.peak} frames={u.frames.peak}"
    let quotas := (Named.Grant.funding grants r.log).map fun (tag,d) =>
      s!"quota {tag} peak={d.peak} net={d.net} returned={d.remaining d.peak}"
    return String.intercalate "\n" (cost :: quotas)
  if mode == "verify" then return ← verify block.code args
  if mode == "require" then return ← storage block.code args
  let b ← readBudget args
  let receipt ← Evaluate.runBudget block.code b
  let u := receipt.out.2
  let totals := s!"grant={u.steps.peak} work={u.steps.net} cells={u.cells.peak} frames={u.frames.peak}"

  if mode == "trace" then
    return String.intercalate "\n" (receipt.log.map event ++ [totals])
  return totals

private def checkLimits {root} (p : Named.Parsed root) (limits : Limits) : Except String Unit :=
  match limits with
  | none => .ok ()
  | some caps => Named.Grant.checkLimits p.pool.grants caps

private def withPool {α : Type} (root : Modules.Project) (limits : Limits)
    (f : Named.Parsed root → Except String α) : Except String α := do
  match Named.parsePool root with
  | .error e => throw e
  | .ok p =>
    checkLimits p limits
    f p

private def checkPool {root : Modules.Project} (p : Named.Parsed root) (args : List String) :
    Except String { _msg : String // p.Honors } := do
  match declared : p.claim with
  | none =>
    return ⟨← evalBlock "check" p.block args, by
      intro c h
      rw [declared] at h
      contradiction⟩
  | some c =>
    let proof ← certifyGoal p.block.code c.goal c.budget.cells
    let cost ← (evalBlock "check" p.block args).mapError fun msg =>
      s!"{proof.val}\n{msg}"
    return ⟨cost ++ "\n" ++ proof.val, by
      intro other h
      cases Option.some.inj (declared.symm.trans h)
      exact proof.property⟩

private def describeNext (root : Modules.Project) (tag : String) (n : Nat) : Except String String := do
  let some k := root.types.entries.lookup tag | throw s!"unknown owner type '{tag}'"
  let mut lines := [s!"{tag} size={n}"]
  for (role, mode) in [("resume", Named.Method.resume), ("cancel", Named.Method.cancel)] do
    let c ← Named.nextContract root.types root.procs (.sealed tag k) mode
    let sig := c.signature
    let b := sig.bill.budget n
    lines := lines ++ [s!"{role} {sig.heading}",
      s!"  steps<={b.steps} cells<={b.cells} frames<={b.frames} output_size<={n + sig.bill.growAt n}"]
      ++ sig.clauses.map (fun x => "  ensures " ++ x.describe)
  return String.intercalate "\n" lines

/-- The strict command returns the same proposition as the linked header
check, quantified over every provider satisfying the interfaces. -/
private def portableHeader {root} (p : Named.Parsed root) (c : Named.Claim) :
    Except String { _msg : String // ∀ env s, c.budget.cells ≤ s →
      Verify.Holds (p.block.link env) c.goal s } := do
  if budget : p.block.portableCheck c.budget = true then
    let output ← portableResult p.block c.observation
    let bounds := p.pool.fundedRanges
    if paid : Named.coversSpending bounds c.spends = true then
      let msg := estimate p.block.portableQuote ++ "\nportable header proved" ++
        describeClaim c.goal
      return ⟨msg,p.funded_output c.budget budget paid output.property⟩
    throw (s!"cannot prove{showSpending c.spends} across procedure changes\n" ++
      s!"portable spending=[{showAmounts bounds}]")
  throw (exceeds "portable" p.block.portableQuote c.budget)

private def portablePool {root} (p : Named.Parsed root) (args : List String) : Except String String := do
  if args.contains "--header" then
    unless args == ["--header"] do
      throw "--header takes all limits and observations from the pool header"
    let some c := p.claim | throw "--header requires a declared pool budget"
    return (← portableHeader p c).val
  let (limits,asked) ← spendingArgs args
  let budget := match limits.head?.map beforeDrops, p.claim with
    | none, some c | some false, some c =>
      [toString c.budget.steps, toString c.budget.cells, toString c.budget.frames] ++ limits
    | _, _ => limits
  let cost ← evalBlock "portable" p.block budget
  let bounds := p.pool.fundedRanges
  let detail := s!"portable spending=[{showAmounts bounds}]"
  unless Named.coversSpending bounds asked do
    throw s!"cannot prove{showSpending asked} across procedure changes\n{detail}"
  let cost := match p.claim with
    | some c => if c.observation == .any then cost
      else cost ++ "\nuse --header to require every header clause"
    | none => cost
  let header := (p.claim.map Named.Claim.spends).getD []
  if bounds.isEmpty && header.isEmpty then return cost
  let summary := cost ++ "\n" ++ detail
  if header.isEmpty then return summary
  if Named.coversSpending bounds header then return summary ++ "\nheader spending proved"
  return summary ++ s!"\nheader spending unproved (require with --spends {showAmounts header})"

private def namedCommand (mode : String) (root : Modules.Project) (args : List String) (limits : Limits) :
    Except String String := do
  let lib := root.lib
  let ps := root.procs
  if mode == "next" then
    let [tag, size] := args | throw usage
    return ← describeNext root tag (← CLI.natural "handle size" size)
  if mode == "growth" then return ← Modules.growth root args
  let functionPrice := mode == "price" && args.length == 2 && (args.headD "").toNat?.isNone
  if root.tail.head? == some "plugin" && !functionPrice then
    return ← Plugin.Command.source root mode args limits
  if mode == "price" then
    let [fn, size] := args | throw usage
    let n ← CLI.natural "length" size
    if let some p := ps.find? (·.key == fn) then
      let b := p.bill.budget n
      let published := s!"proc {fn} size={n} steps<={b.steps} cells<={b.cells} frames<={b.frames}"
      if p.body.code.weight > Static.linkedWeightLimit then return published
      let u := p.quote n
      return published ++ "\n" ++
        s!"linked steps<={u.steps.peak} cells<={u.cells.peak} frames<={u.frames.peak}"
    return ← Modules.price lib fn n
  if mode == "interface" && !root.tail.isEmpty then throw "expected a library without a pool"
  if root.tail.isEmpty then
    if limits.isSome then throw "--allow requires a pool"
    if root.entries.isEmpty then throw "empty library"
    if mode == "interface" then
      unless args.isEmpty || args == ["--resources"] do throw usage
      return root.describe false (!args.isEmpty)
    unless mode == "check" && args.isEmpty do throw "expected a pool"
    return Gpu.Command.summary root (root.describe true)
  withPool root limits fun p => do
    if mode == "check" then return Gpu.Command.summary root (← checkPool p args).val
    if mode == "portable" then return ← portablePool p args
    let block := p.block
    let evaluate := fun values => evalBlock mode block values p.pool.grants
    let some c := p.claim | return ← evaluate args
    let b := c.budget
    if !args.isEmpty then return ← evaluate args
    if mode == "require" then throw "require needs STEPS FRAMES"
    if mode == "funding" then return ← evaluate [toString b.cells]
    let proof ← checkGoal block.code c.goal b.cells
    if mode == "verify" then return proof
    evaluate [toString b.steps, toString b.cells, toString b.frames]

private def compareLibraries (new old : Modules.Project) :
    Except String { _msg : String // Named.Compatible new old } := do
  unless new.tail.isEmpty && old.tail.isEmpty do throw "replacement requires libraries without a pool"
  if old.entries.isEmpty then throw "empty reference library"
  for (tag,k) in old.types.entries do
    unless new.types.entries.lookup tag == some k do throw s!"incompatible owner type '{tag}'"
  if types : new.types.covers old.types then
    match words : Modules.against new.lib old.lib with
    | .error e => throw e
    | .ok msg =>
      if procs : Named.conforms new.procs old.procs then
        let parts := [if old.lib.names.isEmpty then "" else msg,
          if old.types.entries.isEmpty then "" else s!"checked {old.types.entries.length} linear types",
          if old.procs.isEmpty then "" else
            s!"checked {old.procs.length} procedure contract{if old.procs.length == 1 then "" else "s"} including dispatch and declared facts " ++
            "(portable admission preserved, concrete budgets and data checked by relink)"]
        return ⟨String.intercalate "\n" (parts.filter (!·.isEmpty)), types, procs, msg, words⟩
      else
        let some missing := old.procs.find? (fun b => !(new.procs.any (·.replaces b))) |
          throw "procedure mismatch"
        if let some candidate := new.procs.find? (·.key == missing.key) then
          for required in missing.clauses do
            unless candidate.clauses.any (·.covers required) do
              throw s!"procedure '{missing.key}' does not preserve ensures {required.describe}"
        let required := (Modules.PublicDecl.proc missing.signature).render false
        let actual := match new.procs.find? (·.key == missing.key) with
          | some p => (Modules.PublicDecl.proc p.signature).render false
          | none => "missing"
        throw s!"cannot prove procedure signature and bounds for '{missing.key}'\nrequired {required}\nprovided {actual}"
  else
    for (tag,methods) in old.types.resumptions do
      if new.types.resumption tag != some methods then
        throw s!"missing or changed resumption contract for '{tag}'"
    for (tag,_) in old.types.entries do
      for (label,path) in old.types.measures tag do
        unless (new.types.measures tag).lookup label == some path do
          throw s!"missing or changed public measure '{tag}.{label}'"
    throw "incompatible owner measures"

private def against (path ref : String) : IO (Except String String) := do
  let provider ← Modules.graph path
  let reference ← Modules.graph ref
  match provider, reference with
  | .error e, _ | _, .error e => return .error e
  | .ok new, .ok old =>
    match Modules.elaborate new, Modules.elaborate old with
    | .ok impl, .ok spec => return (compareLibraries impl spec).map Subtype.val
    | .error e, _ | _, .error e => return .error e

private abbrev UseRebuilt (α : Type) := ∀ {files provider key},
  Named.Rebuilt files provider key → List Modules.SourceFile → String → Except String α

private def relinkGraphs {α : Type} (files provider : List Modules.SourceFile) (key : System.FilePath)
    (library : Bool) (visit : UseRebuilt α) : Except String α := do
  match orig : Modules.registry files with
  | .error e => throw e
  | .ok [] => throw "empty dependency graph"
  | .ok ((entry,client) :: imports) =>
    if entry == key then throw "cannot replace the client itself"
    match found : imports.lookup key with
    | none => throw "reference library is not an import of the client"
    | some spec =>
      if library then
        unless client.tail.isEmpty do throw "--owner requires a library"
      else unless client.tail.head? == some "pool" || client.tail.head? == some "plugin" do
        throw "expected a pool client or plugin"
      match swap : Modules.rewire files provider key with
      | .error e => throw e
      | .ok plan =>
        match rebuilt : Modules.registry plan.sources with
        | .ok ((path,candidate) :: rest) =>
          if same : entry = path ∧ client.tail = candidate.tail then
            match supplied : rest.lookup plan.target with
            | none => throw "replacement absent from rebuilt graph"
            | some impl =>
              let ok ← compareLibraries impl spec
              visit ⟨⟨client,candidate,same.2⟩,entry,imports,plan,impl,spec,rest,orig,found,swap,
                by dsimp only; rw [same.1]; exact rebuilt,supplied,ok.property⟩ plan.sources ok.val
          else throw s!"relink changed the client {client.tail.headD ""} source"
        | .ok [] => throw "empty dependency graph"
        | .error e => throw e

private def swapGraph {α : Type} (files : List Modules.SourceFile) (old new : String)
    (library : Bool) (visit : UseRebuilt α) : IO (Except String α) := do
  let key ← try IO.FS.realPath old catch _ => return .error "cannot resolve reference library"
  match ← Modules.graph new with
  | .error e => return .error e
  | .ok provider => return relinkGraphs files provider key library visit

private def withSwap {α : Type} (client old new : String) (visit : UseRebuilt α) :
    IO (Except String α) := do
  match ← Modules.graph client with
  | .error e => return .error e
  | .ok files => swapGraph files old new false visit

private def relinkPool {files provider key} (s : Named.Rebuilt files provider key)
    (limits : Limits) : Except String { _msg : String // Named.Relinked files provider key } := do
  match Named.parsePool s.client, Named.parsePool s.candidate with
  | .error e, _ => throw e
  | _, .error e => throw s!"relinked client: {e}"
  | .ok p, .ok q =>
    checkLimits p limits
    checkLimits q limits
    let before ← checkPool p []
    let after ← (checkPool q []).mapError (s!"relinked client: {·}")
    return ⟨after.val,s.pool p q before.property after.property⟩

/-- Check every stage's effective contract. The reverse comparison
identifies unchanged admission gates. -/
private def relinkPlugin {files provider key} (s : Named.Rebuilt files provider key)
    (strict : Bool) : Except String Bool :=
  Plugin.Lookup.relink s.toClients strict

private def withFit {α : Type} (path : String) (changes : List (String × String)) (strict : Bool)
    (visit : Modules.Project → String → Except String α) : IO (Except String α) := do
  let mut state ← match ← Modules.graph path with
    | .error e => return .error e
    | .ok files => pure ({ files } : Plugin.Fit.State)
  for (old,new) in changes, i in [:changes.length] do
    let key ← try IO.FS.realPath old catch _ => return .error "cannot resolve reference library"
    match ← Modules.graph new with
    | .error e => return .error e
    | .ok provider =>
      match Plugin.Fit.change state provider key strict compareLibraries with
      | .error e => return .error e
      | .ok s =>
        if i+1 == changes.length then return visit s.candidate s.message
        state := s.after
  return .error "--fit requires --replace OLD NEW"

private def pluginReport (root : Modules.Project) (msg : String) (strict same : Bool)
    (limits : Limits) : Except String String := do
  let policy := if strict then "identical admission gates and offers"
    else if same then "identical admission gates"
    else "admission preserved"
  let report ← Plugin.Command.source root "check" [] limits
  return s!"{msg}\nrelinked plugin ({policy})\n{report}"

private def relink (client old new : String) (limits : Limits) (strict fit : Bool) :
    IO (Except String String) := do
  if fit then
    return ← withFit client [(old,new)] strict fun root msg =>
      pluginReport root (msg ++ "\nchecked replacement bodies at the original stream prices")
        strict true limits
  withSwap client old new fun s _ msg => do
    if s.client.tail.head? == some "plugin" then
      let same ← relinkPlugin s strict
      return ← pluginReport s.candidate msg strict same limits
    if strict then throw "--same requires a plugin"
    let report ← relinkPool s limits
    return msg ++ "\nrelinked client\n" ++ report.val

private def withSource {α : Type} (path : String)
    (structural : Named.Program → Except String α) (named : Modules.Project → Except String α) :
    IO (Except String α) := do
  match ← Modules.readText path with
  | .error e => return .error e
  | .ok src =>
    match Scalar.lex src with
    | .ok ("fn" :: _ :: "(" :: arg :: tail) =>
      if ["buffer","pending","saved","unit","("].contains arg || (arg == ")" && tail.head? != some "returns") then
        match Source.check src with
        | .error msg => return .error msg
        | .ok block => return structural block
    | _ => pure ()
    match ← Modules.graph path (some src) with
    | .error e => return .error e
    | .ok files =>
      match Modules.elaborate files with
      | .error e => return .error e
      | .ok root => return named root

private def located (path msg : String) :=
  let base := (System.FilePath.mk path).fileName.getD path
  if msg.startsWith (base ++ ":") then (path.dropEnd base.length).toString ++ msg
  else s!"{path}: {msg}"

private structure Swaps where
  changes : List (String × String)
  strict : Bool
  fit : Bool

private def parseSwaps : List String → Except String (List String × List (String × String))
  | [] => .ok ([],[])
  | "--replace" :: old :: new :: rest => do
    if [old,new].any (fun k => k == "--replace" || k == "--same" || k == "--fit") then
      throw "expected --replace OLD NEW"
    let (args,more) ← parseSwaps rest
    return (args,(old,new) :: more)
  | "--replace" :: _ => .error "expected --replace OLD NEW"
  | arg :: rest => do
    let (args,more) ← parseSwaps rest
    return (arg :: args,more)

private def swapOptions (args : List String) (changes : List (String × String)) :
    Except String (List String × Swaps) := do
  for flag in ["--same","--fit"] do
    if args.contains flag && changes.isEmpty then throw s!"{flag} requires --replace OLD NEW"
    if args.count flag > 1 then throw s!"duplicate {flag}"
  return ((args.erase "--same").erase "--fit",⟨changes,args.contains "--same",args.contains "--fit"⟩)

private def replacement (opts : List String) : Except String (List String × Swaps) := do
  let (args,changes) ← parseSwaps opts
  swapOptions args changes

private def checkSwap {files provider key} (s : Named.Rebuilt files provider key)
    (owner : Option Wasm.Command.OwnerRequest) (strict : Bool) : Except String Unit := do
  match owner with
  | none =>
    unless s.client.tail.head? == some "plugin" do throw "--replace requires a plugin"
    discard <| relinkPlugin s strict
  | some (name,limit,spare) =>
    match Owner.relink s name limit (Owner.Origin.ofOption spare) strict with
    | .ok _ => pure ()
    | .error msg => throw msg

/-- Recheck each step against the graph of the previous step. Never
reload an earlier client or silently drop a failed substitution. -/
private def withProvider {α : Type} (path : String) (swaps : Swaps)
    (structural : Named.Program → Except String α) (named : Modules.Project → Except String α)
    (owner : Option Wasm.Command.OwnerRequest := none) : IO (Except String α) := do
  if swaps.fit then
    if owner.isSome then return .error "--fit requires a plugin"
    return ← withFit path swaps.changes swaps.strict fun root _ => named root
  let ((last,target) :: earlier) := swaps.changes.reverse | return ← withSource path structural named
  let mut files ← match ← Modules.graph path with
    | .error e => return .error e
    | .ok sources => pure sources
  for (old,new) in earlier.reverse do
    let updated ← swapGraph files old new owner.isSome fun s next _ => do
      checkSwap s owner swaps.strict
      return next
    match updated with
    | .error e => return .error e
    | .ok next => files := next
  swapGraph files last target owner.isSome fun s _ _ => do
    checkSwap s owner swaps.strict
    named s.candidate

private def sourceCommand (mode path : String) (args : List String) (limits : Limits) :
    IO (Except String String) := do
  let (args,swap) ← match replacement args with
    | .error msg => return .error msg
    | .ok pair => pure pair
  let (args,packing) ← match Wasm.Command.takePacking args with
    | .error msg => return .error msg
    | .ok pair => pure pair
  if let some flag := packing.flag then
    unless mode == "trace" do return .error s!"{flag} requires trace, target, compile or certify"
    if args.contains "--wasm" then return .error s!"--wasm determines the layout, omit {flag}"
  let (rest,bytes) ← match args with
    | "--wasm" :: more => do
      unless mode == "trace" do return .error "--wasm requires trace"
      let file :: rest := more | return .error "expected --wasm MODULE"
      match ← Wasm.Command.read file with
      | .error msg => return .error msg
      | .ok bytes => pure (rest,some bytes)
    | _ => pure (args,none)
  if let flag :: more := rest then
    if let some format := Plugin.Command.FileFormat.flag flag then
      unless mode == "run" || mode == "trace" do return .error s!"{flag} input requires run or trace"
      let file :: options := more | return .error s!"expected {flag} PATH"
      let need := Except.error s!"{flag} input requires a plugin"
      match ← withProvider path swap (fun _ => need)
          (fun root => if root.tail.head? == some "plugin" then Plugin.Lookup.parse root else need) with
      | .error msg => return .error msg
      | .ok e =>
        return ← Plugin.Command.fileAny e.priced (mode == "trace") file options limits
          bytes format e.ports e.lookup packing
  if bytes.isSome || packing != .words then
    let need := Except.error s!"{packing.flag.getD "--wasm"} requires a plugin"
    return ← withProvider path swap (fun _ => need) fun root =>
      if root.tail.head? == some "plugin" then Plugin.Command.source root mode rest limits bytes packing else need
  withProvider path swap (evalBlock mode · rest) (namedCommand mode · rest limits)

private def profile (path : String) (n : Nat) (limits : Limits) : IO (Except String (List Profile.Row)) := do
  let generate := fun (p : Named.Program) => makeTable p.code n
  return (← withSource path generate (fun root => withPool root limits fun p => generate p.block)).mapError
    (located path)

private def uniform (rs : List Profile.Row) :=
  s!"draw={Profile.steps rs} frames={Profile.frames rs}"

private def explore (rows : List Profile.Row) (n : Nat) : String :=
  let header := if Profile.enough rows then s!"minimum for cells>={n} {uniform rows}"
    else s!"no uniform budget for cells>={n}"
  -- A larger pool can take a cheaper branch before a hypothetical peak
  -- is reached. Display each hole between funded intervals with the
  -- first cell count that actually admits a path.
  let (_, lines) := rows.foldl (init := (n, [header])) fun (next, lines) r =>
    let stop := r.gap.map (fun g => r.start + g - 1)
    let u := r.charge
    let lo := max r.start u.cells.peak
    if stop.any (· < lo) then (next, lines) else
      let lines := if next < lo then s!"cells={next}..{lo-1} need {lo} cells" :: lines else lines
      let msg := s!"draw={u.steps.peak} work={u.steps.net} peak={u.cells.peak} " ++
        s!"frames={u.frames.peak} {reportOutputs r}"
      let line := s!"cells={lo}..{(stop.map toString).getD "inf"} {msg}"
      (r.start + r.gap.getD 0, line :: lines)
  String.intercalate "\n" lines.reverse

private def comparePrograms (left right : List Profile.Row) (n : Nat) : Except String String := do
  unless Profile.enough left do throw s!"left program lacks storage for some cells>={n}"
  unless Profile.enough right do throw s!"right program lacks storage for some cells>={n}"
  if let (a,b) :: _ := Profile.conflicts left right then
    let visible := a.published != b.published
    throw (s!"at {max a.start b.start} cells, left {reportOutputs a visible} " ++
      s!"right {reportOutputs b visible}")
  let note := (if left.any (!·.published.isEmpty) then " and publications" else "") ++
    (if left.any (!·.spent.isEmpty) then " and spending" else "")
  return s!"same drops{note} for cells>={n}\nleft minimum {uniform left}\nright minimum {uniform right}"

private def profiles (left : String) (right : Option String) (cells : String) (limits : Limits) :
    IO (Except String String) := do
  match CLI.natural "cell count" cells with
  | .error e => return .error e
  | .ok n =>
    match ← profile left n limits with
    | .error e => return .error e
    | .ok rows =>
      let some path := right | return .ok (explore rows n)
      return (← profile path n limits).bind (comparePrograms rows · n)

private def target (op path : String) (args : List String) (limits : Limits) :
    IO (Except String String) := do
  let (file,opts) := if op == "target" then ("",args) else (args.headD "",args.drop 1)
  if op != "target" && (file.isEmpty || file.startsWith "--") then return .error usage
  let (opts,swap) ← match replacement opts with
    | .ok pair => pure pair
    | .error msg => return .error msg
  let req ← match Wasm.Command.parse (op == "certify") opts with
    | .ok req => pure req
    | .error e => return .error e
  if req.word.isSome && limits.isSome then return .error "--allow requires a pool"
  if req.word.isSome && !swap.changes.isEmpty then return .error "--replace requires a plugin target"
  let mut bytes := none
  if op == "certify" then
    match ← (if file == "-" then Wasm.Command.readStdin else Wasm.Command.read file) with
    | .error e => return .error e
    | .ok b => bytes := some b
  let mut submitted := []
  for candidate in req.candidates, i in [1:9] do
    match ← Wasm.Command.read candidate with
    | .error e => return .error e
    | .ok data => submitted := Wasm.Proposal.mk s!"external-{i}" data :: submitted
  let extra := submitted.reverse
  let compile := fun (block : Named.Program) =>
    Wasm.Command.pool block.code req (op == "target") bytes extra
  let result ← match req.owner,req.word with
  | some (key,limit,spare), _ =>
    withProvider path swap (owner := req.owner)
        (fun _ => .error "--owner requires a procedure library") fun root => do
      Owner.withTarget root key limit (Owner.Origin.ofOption spare) fun a =>
        Plugin.Command.owner a req limits bytes extra
  | none,none => withProvider path swap compile fun root =>
    if root.tail.head? == some "plugin" then Plugin.Command.target root req limits bytes extra else
    match Named.parsePool root with
    | .error e => .error e
    | .ok p => Wasm.Command.namedPool p req limits (fun _ => checkPool p [])
        (op == "target") bytes extra
  | none,some fn => withSource path (fun _ => .error "--word requires a named word function") fun root => do
      let some h := root.lib.words.find? (·.name == fn) | throw s!"unknown word helper '{fn}'"
      Wasm.Command.word h req (op == "target") bytes extra
  match result with
  | .error e => return .error (located path e)
  | .ok out =>
    if op == "compile" then return ← Wasm.Command.write file out
    return .ok out.message

private def dispatch (args : List String) (limits : Limits) : IO (Except String String) := do
  match args with
  | ["--help"] | ["-h"] => return .ok usage
  | ["check", path, "--against", ref] =>
    if limits.isSome then return .error "--allow requires a pool"
    return ← against path ref
  | "gpu" :: path :: key :: opts =>
    match ← withSource path (fun _ => .error "gpu requires named source")
        (fun root => Gpu.Command.find root key) with
    | .error e => return .error (located path e)
    | .ok job => return (← Gpu.Command.run job opts).mapError (located path)
  | ["comptime", path] =>
    return (← withSource path (fun _ => .error "comptime requires named source")
      (fun root => .ok root.stageReport)).mapError (located path)
  | ["explore", path, cells] => return ← profiles path none cells limits
  | ["compare", a, b, cells] => return ← profiles a (some b) cells limits
  | "relink" :: client :: old :: new :: opts =>
    match swapOptions opts [(old,new)] with
    | .error e => return .error e
    | .ok ([],swap) => return ← relink client old new limits swap.strict swap.fit
    | _ => return .error usage
  | "demo" :: rest => return Demo.dispatch rest
  | op :: path :: more =>
    if ["compile","target","certify"].contains op then
      try return ← target op path more limits
      catch e => return .error (toString e)
    if op == "check" || op == "interface" || op == "portable" || op == "run" || op == "trace" || op == "verify" || op == "require" || op == "price" || op == "growth" || op == "next" || op == "funding" then
      try
        return (← sourceCommand op path more limits).mapError (located path)
      catch e => return .error (toString e)
    return .error usage
  | _ => return .error usage

private def command (args : List String) : IO (Except String String) := do
  if let op :: path :: rest := args then
    if ["check","portable","run","trace","verify","require","funding",
        "explore","compare","relink","compile","target","certify"].contains op then
      match quotaOption "--allow" wordAmount rest with
      | .error e => return .error e
      | .ok (more,limits) => return ← dispatch (op :: path :: more) limits
  dispatch args none

def main (args : List String) : IO UInt32 := do
  match ← command args with
  | .ok msg => IO.println msg; return 0
  | .error msg =>
    if msg.endsWith usage && !args.isEmpty then
      let key := "lorenz " ++ args.headD "" ++ " "
      let hint := ((usage.splitOn "\n").find? (·.startsWith key)).getD "see lorenz --help"
      IO.eprintln ((msg.dropEnd usage.length).toString ++ hint)
    else IO.eprintln msg
    return 1
