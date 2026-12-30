# Research for Lorenz

29 December 2026. What existing work and evidence would help most.
An AI assistant and its research agents compiled this page. "I" is that assistant.

No work we examined computes exact steps, memory and call frames at every
memory size when an allocation can be refused. Close relatives exist for each
part, so say "we did not find this combination", never "first".

## Where the evidence led

Update, 30 December 2026. The suggestions below record the original
review. See the [roadmap](Roadmap.md) for current priorities.

- The [memory example](../README.md#when-more-memory-costs-more-steps)
  now links to the gas comparison. A [library algorithm](../experiments/review/partition/README.md)
  also exhibited separate affordable intervals. A caller able to choose
  its grant faces a different problem from one that must accept every
  larger grant.
- We [repeated Trial 3 ten times](../trials/03-sampler/runs/opus-5.6/RESULTS.md)
  and [replayed compiled plugins in Talos](../experiments/compiler/talos/README.md).
  The [supplier trial](../experiments/review/suppliers/RESULTS.md) separated
  price compatibility from behavioral matching.
- We [ran Wanalyze](../experiments/compiler/ceilings/Wanalyze.md) on
  the original ten distinct C binaries. After seeing them we proved
  [fixed bounds](../experiments/compiler/ceilings/README.md) and three
  [length formulas](../experiments/compiler/ceilings/Prices.md). The
  [host check](../experiments/compiler/ceilings/Host.md) and [fresh
  function trial](../experiments/review/outside/RESULTS.md) ended the
  case for developing a general Wasm admission tool on this evidence.

## How far to trust this

The ten findings in the next section were each checked by three separate agents
trying to refute them. The later sections had lighter checks, stated under each
item. Suggested actions are judgments.

## Prior work and WebAssembly

### 1. Prior work covers the broad claims, not the combination

Confidence: high.

Several broad novelty claims are already taken: non-monotone memory effects, exact static bounds, peak-memory or call-frame analysis, compositional verified memory contracts, and verified memory bounds carried through a compiler. What remains defensible is the combination: exact minimum steps, peak cells and call frames at every pool size, where allocation can be refused and a retry changes the work done.

**Suggested action.** Replace any 'novel' or 'first' wording with 'we did not find this combination in the works we compared', and publish a comparison table with one row per work below.

**Checked.** FIFO paging can fault more with more frames (Fornai and Ivanyi 2010, crediting Belady 1965 and Belady, Nelson and Shedler 1969). Ngo et al. (IEEE S&P 2017) derive exact consumption such as 5|h|+1 for constant-resource programs. Albert et al. (TACAS 2015) infer upper bounds on peak memory, connections and activation-record stack. IrisFit (TOPLAS 2025) gives mechanized compositional heap bounds. CakeML (OOPSLA 2020) carries space safety down to machine code.

**Our inference.** None of the six is a counterexample to the narrow claim, because none models a refused allocation that the program can branch on together with need as a function of pool size. That conclusion covers only these works and does not prove novelty.

Sources: [arxiv.org/pdf/1003.1336](https://arxiv.org/pdf/1003.1336), [arxiv.org/abs/1801.01896](https://arxiv.org/abs/1801.01896), [docta.ucm.es/bitstreams/9cdf0da1-e68f-4c13-9f51-f30cc6afce8c](https://docta.ucm.es/bitstreams/9cdf0da1-e68f-4c13-9f51-f30cc6afce8c/download), [iris-project.org/pdfs/2025-toplas-willitfit.pdf](https://iris-project.org/pdfs/2025-toplas-willitfit.pdf), [research.chalmers.se/publication/521168](https://research.chalmers.se/publication/521168), [arxiv.org/abs/2611.31430](https://arxiv.org/abs/2611.31430)

### 2. CrossCheck I: a Lean 4 cost checker

Confidence: medium.

CrossCheck I (Luca Dall'Olio, arXiv 2611.31430, v1 of 23 Nov 2026) is the closest work in the same proof assistant. It has a Lean 4 cost logic, an integer-only certificate checker with a soundness theorem, and calls checked against callee summaries or assumed contracts.

**Suggested action.** Do not claim to be the first or only Lean 4 resource-bound checker. Write a side-by-side comparison and port a few of its examples. State the real differences: exact need rather than upper bounds, a memory-pool model, and an automatic recheck that names the first failing size after a library swap.

**Checked from the full text.** An accepted certificate bounds the cost of every execution, terminating or not. Bounds may be affine or quadratic in the parameters. The checker excludes recursion, and the paper excludes pointers and dynamic allocation. Assumed contracts are trusted. Its only space result is an upper bound on call-stack depth (Proposition 49). The author reports about 11,000 lines over mathlib, 499 theorems and no sorry; nobody here built it.

**Our inference.** Theorem 38 is relative to contracts, so a conforming replacement would preserve the client bound in principle. Library swapping alone is therefore a weak differentiator. Confidence is medium because this is one recent single-author preprint with no peer review stated.

Sources: [arxiv.org/abs/2611.31430](https://arxiv.org/abs/2611.31430)

### 3. Talos: an executable WebAssembly model in Lean 4

Confidence: high.

Talos is an executable Lean 4 WebAssembly semantics in active development, and is the strongest available oracle for a project-owned Wasm model.

**Suggested action.** Build an external differential test, not a dependency: print emitted modules to WAT with wasm-tools, run both models, and compare results and traps. Compare step counts only after filtering out Talos's administrative transitions. Pin a commit and date.

**Checked from the repository.** The small-step function is proved sound and complete against a relational semantics, and runSteps uses one unit of fuel per transition. The CLI caps steps at 1,000,000 by default and exits with code 2 when fuel runs out. The interpreter package requires Mathlib v4.36.0, the licence is AGPL-3.0, and the decoder reads WAT only, so wasm-tools joins the trusted base of a byte-level check. The README calls it work in progress.

**Our inference.** External use is realistic, while importing it would end the project's no-dependency property and bring in copyleft terms. The CLI does not appear to print a step count, so an exact count would need a Lean call or a search over fuel values.

Sources: [github.com/cajal-technologies/talos](https://github.com/cajal-technologies/talos), [neurips.cc/virtual/2026/171445](https://neurips.cc/virtual/2026/171445)

### 4. A conformance bar for Lean WebAssembly models

Confidence: medium.

The NeurIPS 2026 workshop paper 'Verifying Compiler-Emitted WebAssembly in Lean' reports 99% of official conformance-suite records passing, with no semantic failures. That is a useful bar for another Lean Wasm model.

**Suggested action.** Publish the project's own conformance results per file for its supported subset, counting skipped and wrongly accepted modules separately. Test stack exhaustion explicitly.

**Checked.** The 99% figure is the authors' own, stated in the abstract, which does not explain the remaining 1%. The Talos test report has 64,801 passes out of 65,142 records. It counts 29 modules that should have been rejected as skipped, and it does not run the 15 stack-exhaustion tests. About 26,000 records are in SIMD files, so the headline percentage says little about a small subset.

**Our inference.** The paper appears to describe Talos, judging by its features and contributor names, but the abstract hides the system name. Treat the two as one line of evidence.

Sources: [neurips.cc/virtual/2026/171445](https://neurips.cc/virtual/2026/171445), [github.com/cajal-technologies/talos](https://github.com/cajal-technologies/talos)

### 5. People review a short contract, agents prove the rest

Confidence: medium.

The split in which people review a short contract while agents discharge machine-checked obligations has already been shown at the Wasm level. The same paper also illustrates the question this project answers: its merge sort theorem allows an out-of-memory trap, and the abstract gives no sufficient memory size.

**Suggested action.** Cite it as prior work for the review model. Then build a comparable allocating example whose public contract states the exact need at every pool size, and measure how many lines a reviewer must read.

**Checked from the abstract.** The human-reviewed contract for binary GCD is six lines. For a merge sort of 56 linked functions, compiled from Rust at optimization level 3, every finite terminal execution either writes a sorted permutation or ends in a designated out-of-memory trap.

**Our inference.** This overlaps with 'AI-proved, human-reviewed contract', not with AI-authored code, because the case studies are compiled Rust. The abstract mentions no step or memory budgets, contract-only cost prediction or supplier swapping. The full text was not accessible, so check it before calling the memory gap a limitation of that work.

Sources: [neurips.cc/virtual/2026/171445](https://neurips.cc/virtual/2026/171445)

### 6. Three kinds of price: at most, exactly, at least

Confidence: medium.

Ngo et al. give one typing scheme for three kinds of price: affine potential for upper bounds, linear for constant (exact) consumption, and relevant for best-case lower bounds.

**Suggested action.** Consider at_most, exactly and at_least as the three interface price forms, and cite this paper for the idea. Define 'exactly' as net or peak use, because the paper's result is about net use only.

**Checked.** The paper states the affine, linear and relevant mapping, reports Agda soundness proofs, and implements all three systems in Resource Aware ML. Exactness holds only for programs whose consumption does not depend on the execution path; other programs get separate upper and lower bounds. The lower bounds are on best-case cost and do not show that an upper bound is tight.

**Our inference.** Applying this to interface prices is our suggestion, not the authors'. Theorem 2 leaves surplus resource unused, so in that system more resource never changes the evaluation.

Sources: [arxiv.org/abs/1801.01896](https://arxiv.org/abs/1801.01896)

### 7. IrisFit and CakeML: the strongest verified memory work

Confidence: high.

IrisFit and the CakeML space semantics are the strongest verified memory baselines, and both prove sufficiency rather than exact need.

**Suggested action.** Compare on three axes: sufficient versus exact, blocking or assumed-available versus refusable allocation, and per-program proof versus automatic calculation. Do not present compositional memory contracts or compiler-preserved bounds as new.

**Checked for IrisFit (Moine, Chargueraud and Pottier).** A program verified with S space credits cannot run out of space at heap limit S. An allocation that does not fit blocks and does not return a refusal. The logic is compositional and mechanized in Coq.

**Checked for CakeML (Gomez-Londono et al. 2020).** Under is_safe_for_space, machine-code behaviour equals source behaviour, including the garbage collector and bignum library. The user must prove that premise for each program, and the authors say module cost analyses cannot in general be reused across programs. The 2021 follow-up adds a more compositional heap measure and should be cited too.

**Our inference.** Library-level prices are a real difference from CakeML, but not from the wider field.

Sources: [iris-project.org/pdfs/2025-toplas-willitfit.pdf](https://iris-project.org/pdfs/2025-toplas-willitfit.pdf), [research.chalmers.se/publication/521168](https://research.chalmers.se/publication/521168)

### 8. Belady's anomaly: more memory, more page faults

Confidence: high.

Belady's anomaly is the best-known precedent for extra memory costing more, and the damage has no constant bound.

**Suggested action.** Open the explanation of non-monotone need with it, cite the 1969 CACM paper and the 2010 result, and say directly that the mechanism here is different. A small FIFO-paging program written in the language would make a good worked example.

**Checked.** For any L there are memory sizes m < M and a reference string where FIFO faults more than L times as often with the larger memory, which disproves the conjectured bound of 2. One verifier simulated the paper's counterexample and got 78 versus 161 faults. The result needs growing memory sizes: for fixed m and M the anomaly is bounded. It applies to FIFO, not to stack algorithms.

**Our inference.** This is an analogue only. Paging changes the fault count on a fixed trace, whereas a refused allocation changes the program's control flow. Confidence is high despite the single source because it is a mathematical result that was partly rechecked by simulation.

Sources: [arxiv.org/pdf/1003.1336](https://arxiv.org/pdf/1003.1336)

### 9. WasmCert-Rocq: a second independent model

Confidence: medium.

WasmCert-Rocq (formerly WasmCert-Coq) is a second external Wasm semantics, developed separately in Rocq and actively maintained.

**Suggested action.** Use its extracted interpreter as a second differential oracle, at v2.2.1 or later. Do not plan a formal Lean-to-Rocq link for version 0.1.

**Checked.** It formalises Wasm 2.0 with subtyping and tail calls, and v2.2.2 was released on 17 Dec 2026. SIMD execution is delegated to reference-implementation functions, and the binary parser is described as experimental and unverified. Two inconsistent axioms were fixed on 12 Oct 2026, which is why older versions should be avoided.

**Our inference.** Its reduction steps need not equal the project's instruction count, so compare results and traps first.

Sources: [github.com/WasmCert/WasmCert-Coq](https://github.com/WasmCert/WasmCert-Coq)

### 10. Peak-cost inference (Albert et al., 2015)

Confidence: medium.

Albert, Correas and Roman-Diez (TACAS 2015) is the reference for generic peak-cost inference, and is close to the project's peak cells and call frames.

**Suggested action.** Cite it wherever peak memory or call frames are introduced, and define 'non-monotone need' explicitly. In that paper the related idea is use rising and falling over time in one run, not need varying with pool size.

**Checked.** Theorems 2 and 3 prove only that the true peak is at most the inferred bound. Bounds are functions of input sizes. The semantics of acquire has no capacity limit and no failure case. The paper measures activation-record stack size on 6 benchmarks.

**Lead, not checked.** A verifier pointed to Chu, Jaffar and Maghareh, 'Symbolic Execution for Memory Consumption Analysis' (LCTES 2016), as much closer to exact peak memory. Read it before publishing any exactness claim.

Sources: [docta.ucm.es/bitstreams/9cdf0da1-e68f-4c13-9f51-f30cc6afce8c](https://docta.ucm.es/bitstreams/9cdf0da1-e68f-4c13-9f51-f30cc6afce8c/download)

## Prior work the main run missed

### Success in separate budget ranges is already described for Ethereum gas

Cabral, Antonino and Sampaio (January 2025) define the minimum gas limit over a set of non-reverting intervals. Their example succeeds from 21,275 to 51,223 gas, fails above that, and succeeds again from 20,021,255. The standard binary-search estimator misses the lower range. They say typical contracts have a single range.

**Suggested action.** Cite it first when introducing the README chart. The difference: there the budget itself is what the program inspects, and the ranges are searched for by running, not computed and proved.

I read the relevant section. [Source, page 18](https://arxiv.org/pdf/2501.04483#page=18)

### Precise peak-memory analysis for bounded loops exists

Chu, Jaffar and Maghareh (LCTES 2016) unroll bounded loops symbolically and handle both allocation and release. It is a worst-case analysis. A text search of the paper found no treatment of a refused allocation.

**Suggested action.** Read in full before making any claim about exact peak memory.

I read the abstract and introduction and searched the rest. [Source](https://www.comp.nus.edu.sg/~joxan/papers/LCTES16.pdf)

### Wanalyze already bounds WebAssembly instruction counts

It calls itself the first published tool to bound the worst-case cost of WebAssembly functions. Bounds are conservative, cover one function at a time and are not formally proved. Mechanized proof is listed as future work.

**Suggested action.** Do not claim to be first at static WebAssembly bounds. Compare on proof and on whole programs.

**Project follow-up, 30 December.** We [tested two analyses of our own](../experiments/review/ceilings/RESULTS.md)
on clang output. The [prefix theorem](../Lorenz/Wasm/Ceiling/Certificate.lean)
addresses one invocation with arbitrary import results. The
[worker proof](../Proofs/BatchAccount.lean) separately covers several
Lorenz modules and a modeled host. We then [ran the public Wanalyze
executable](../experiments/compiler/ceilings/Wanalyze.md) on the same
ten distinct binaries. All ten yielded expressions containing symbolic
loop counts. The build reproduced the upstream bubble-sort expression.
The remaining comparison is what it takes to turn these expressions
into trustworthy decisions under [a real host's meter](../experiments/compiler/ceilings/Host.md).

I confirmed the first-tool, upper-bound and future-work statements; one agent read the rest. [Source](https://systemf.epfl.ch/etc/vstte2025/preprints/Bounding%20the%20Execution%20Cost%20of%20WebAssembly%20Functions.pdf)

### Scheduling theory has the same surprise

Graham's 1966 paper on multiprocessing anomalies shows that adding processors can lengthen the time to finish a fixed set of tasks.

**Suggested action.** Mention beside Belady's anomaly as a second classical relative.

Search result and lecture slides only; the original papers were not read. [Source](https://www.cs.hmc.edu/courses/2009/fall/cs156/SchedulingAnomalies.pdf)

## AI authors and how to test them

### One attempt is weak evidence

On a 500-task benchmark, single-run scores moved by 2.2 to 6.0 percentage points depending on the run. Temperature 0 did not remove the variation. The authors recommend several independent runs per task.

**What we did.** Later trials fix the number of independent runs in advance.

Two agents read it. [Source](https://arxiv.org/abs/2602.07150)

### Composition is where AI-written verified code fails

On 300 Dafny programs chaining two to five functions, the best model verified about 7% within eight attempts. Contracts too weak or fragile to compose caused 39.2% of the analysed failures. Resource bounds are explicitly out of scope. The paper's own headline averages do not match its table, so cite per-model figures.

**Suggested action.** Use it to motivate contract-only budgets, and say that resource prediction is the gap.

Two agents read it. [Source](https://arxiv.org/abs/2509.23061)

### Accepted proofs can prove very little

In one reproduced pipeline the verifier accepted 99.1% of samples, but only 1.9% had a postcondition referring to the specification. The authors attribute this to the prompt and metric, not to model ability.

**Suggested action.** Keep the manual review of construction and reasoning. Never report checker acceptance alone.

Two agents read it. [Source](https://arxiv.org/abs/2611.05590)

### Verified code is hardest for models in Lean

Best single-model success was 67.5% in Dafny, 30.9% in Verus and 17.9% in Lean. The often-quoted 82, 44 and 27% count a task if any model solved it. In a small manual sample about 9% of specifications were too weak.

**Suggested action.** Quote the single-model figures.

One agent read it; a second saw the figures only in a summary. [Source](https://arxiv.org/abs/2509.22908)

### Models miss hidden costs

Asked to count floating-point operations in GPU kernels from source, reasoning models did well when costs were visible and were off by orders of magnitude when an operation implied extra work.

**Suggested action.** Test hidden costs, such as the price of a failed attempt. Trial 3 already includes one.

Two agents read it. [Source](https://arxiv.org/abs/2512.04355)

## Real failures that resemble the problem

### Cloudflare, 18 November 2025

A database change doubled a generated file. It exceeded a limit of 200 features that existed so memory could be allocated in advance, and the proxy panicked.

**Suggested action.** Use as the main example of a supplier breaking an unstated resource assumption. It is a data change, not a library swap.

Two agents read it. [Source](https://blog.cloudflare.com/18-november-2025-outage/)

### Polkadot, 24 May 2021

A fixed 64 MB WebAssembly memory limit was too small for one block, and block production stopped. Doubling it fixed that. A changed Rust library function later made two builds disagree.

**Suggested action.** Use for fixed WebAssembly pools. It does not show more memory causing a failure.

Two agents read it, on a preview mirror of the original. [Source](https://polkadot-preview.vercel.app/blog/a-polkadot-postmortem-24-05-2021)

### Ethereum's 2019 gas repricing

Contracts that gave callees a fixed amount of gas were predicted to break when prices rose. In one, running out would have been read as a result of zero.

**Suggested action.** Use to show why a price is part of an interface. These were predictions made beforehand, not recorded losses.

One agent read it. [Source](https://gist.github.com/ritzdorf/1c6bd72955391e831f8a397d3152b4e0)

## WebAssembly limits outside the proof

### Wasmtime's native stack limit is not deterministic

Maintainers say the overflow point varies with version, optimizations and platform. They suggest counting stack use inside the module for repeatable behaviour.

**Suggested action.** Cite it as the reason engine stack space is outside the guarantees.

One agent read it; a 2024 forum thread. [Source](https://bytecodealliance.github.io/zulip-archive/stream/217126-wasmtime/topic/.60Config.3A.3Amax_wasm_stack.60.20determinism.html)

### finite-wasm specifies gas and stack limits as traps

Both are checked while running, and the size of a stack entry is left to the host.

**Suggested action.** Compare its abstract stack model with the operand and control-depth bounds.

One agent read it. [Source](https://docs.rs/crate/finite-wasm/0.6.1/source/spec/runtime.mkd)

## Not established

- A documented outage where extra memory itself caused the failure.
- Any study of AI authors predicting exact budgets from contracts alone.
- Direct comparison with calf and decalf, time credits, CerCo, CompCert-based stack bounds, parametric worst-case timing or SpecTec.
- eBPF and embedded use cases, and how similar small tools gained users.
- The full text of the NeurIPS 2026 WebAssembly paper. Only its abstract was readable.
