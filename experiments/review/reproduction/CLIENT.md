# Decide before acquiring a message

Use the unpacked Lorenz release and Node.js. Your client receives a
byte count and resource grant from a dispatch queue. Reading the actual
payload is expensive. Choose a deployment before doing that work.
Read `experiments/review/batch/README.md`. You may consult the public
guides. Use these public exports from `./experiments/review/batch/budget.mjs`.

- `planBatch(length, auditLength, grant, target)` returns `null` when
  no candidate fits, otherwise `{provider, quote}` for the lowest
  eligible guest operation ceiling. The stable order on ties is
  `rows`, `fast`, `original`.
- `openFunded(audit, provider)` creates a fresh worker. Its `run(request,
  grant, publish)` method returns a receipt with `reason` and `spent`.
  Its `read()` method gives the current audit as an array of words.

## Predict first

Before coding or running the checker or worker, write `prediction.json` with exactly
these keys. The wire bytes are `7,70,1,20,7,30`. Each of these bytes
encodes one word. The control total is 120, the prior audit is `[99]`,
and the snapshot maps 7 to 100 and 1 to 21. All request resources are
ample, the policy's installation limit is eight levels of control
nesting and the sink accepts. The payment policy visits each distinct
payee once in first appearance order. It emits a triple of payee,
total and unused allowance for each.

- `provider` is the selected provider's name.
- `audit` is the complete final audit.
- `spent` is the number of charged callbacks including private transfers.
- `missingSpent` is the number charged if key 1 is missing.
- `refusedAudit` is the final audit if the sink refuses instead.
- `noneFits` is a Boolean. Would all candidates be excluded by limiting
  both depth to seven and installation operations to eight million?

## Deliver

Write `client.mjs` at the archive root. Export a synchronous function
`dispatch({length, audit, grant, target}, acquire, publish)`. Save a
copy as `first.mjs` before running any code. Leave that copy and the
prediction unchanged when testing and revising.

1. Use the planner above. If there is no plan, return `null` without
   acquiring data or calling the sink.
2. Otherwise call `acquire()` exactly once to get `{bytes, control,
   limits}`. If the returned byte count differs from `length`, throw
   `RangeError` before publication. Here `bytes` is an ordinary array
   and `limits` is a Map. All other arguments have valid types and
   sizes.
3. Use the worker above and pass through the supplied synchronous
   Boolean `publish` callback. Return exactly `{provider, reason, spent,
   audit}` with the selected name, receipt fields and final audit.
   Keep the caller's audit and grant unchanged. Each dispatch is
   independent.

For your own tests set `LORENZ=./lorenz` and use a grant of the form
`{source:{steps:6000000,cells:30000,frames:1},owner:{steps:200000,
cells:30000,frames:2},calls:300,guestOps:12000000}`. Valid examples
of `target` include `{}` and `{control:8,ops:8000000}`.
