# Fit a replacement to an existing plugin budget

A warehouse client booked 66 steps per bin, plus separate charges for holds
and startup. A supplier publishes 78 per bin. [Ordinary replacement](PluginReplacement.md)
cannot establish compatibility from those promises. With `--fit`, Lorenz
checks the supplier's own declaration first, then tries to prove the old
prices directly from the same checked stream body. Neither file changes.

**Use `--same` as well when delivery must agree.** A provider that always
refuses to send anything can be cheap enough to fit. The example below
asks for both proofs.

## Try the warehouse example

Run from the root of the download or checkout with Node.js.
This uses client 3 and supplier 2
from the [booking trial](../experiments/review/booking/RESULTS.md).

```sh
l=./lorenz
if [ ! -x "$l" ]; then l=.lake/build/bin/lorenz; fi
[ -x "$l" ] || lake build lorenz
root=experiments/review/booking/attempts
client=$root/3/design/client.lor
old=$root/3/design/bins.lorlib
new=$root/2/supply/swap.lorlib
dir=$(mktemp -d)
"$l" relink "$client" "$old" "$new" --fit --same
"$l" compile "$client" "$dir/bins.wasm" --replace "$old" "$new" --fit --same --pages 1
"$l" certify "$client" "$dir/bins.wasm" --replace "$old" "$new" --fit --same --pages 1 \
  --lengths 6,1 --quote-json
LORENZ="$l" node tools/plugin.mjs "$dir/bins.wasm" 17,7,3,18,5,2 --reader 18 246 11 1 1 10 \
  --certify "$client" --replace "$old" "$new" --fit --same --pages 1
```

Two bins and one hold cost 246 steps, 11 cells and one frame. Item 17 has
four available units, so the plugin orders six to reach ten. Item 18 is on
hold. Expect status 4 and `[17,6]`. Change 246 to 245 and the guest denies
the request before calling the host.

## What stays fixed

- Each stream in the old interface keeps its step and peak output bounds,
  including any per-reader rates. Reader names can change. Their positions
  and any promised record field order must agree. The other exports still
  undergo ordinary compatibility checks.
- The plugin must admit and deny exactly the same requests, even if the
  supplier is cheaper or the client inherits its provider's price. Lorenz
  checks both directions for the whole pipeline. It also checks the lookup
  edge and ordered destinations. Target code size and instruction counts
  may change. Check target limits separately.
- One `--fit` applies to all `--replace OLD NEW` pairs in order on a plugin
  command. Each OLD must still be imported at that step. Each replacement
  keeps the previous installation's promises and rechecks them after
  rebuilding dependencies. Re-exports share the defining module's binding.
  Conflicting prices for one binding fail, as does any unproved bound.
  `--owner` and closed pools do not support fitting.
- The proof applies to this installation. Repeat the options for compilation,
  pricing and certification. `interface` and `check NEW --against OLD` still
  use the supplier's public contract.

## Evidence and limits

In [Fit.lean](../Lorenz/Plugin/Fit.lean), `State.source` relates the installed
streams to the original checked declarations. `Proofs.pass` and `Proofs.run`
preserve execution. `Proofs.covered` bounds the original pass at arbitrary
reader lengths, including peak space for writes later discarded.
[`Lookup.relink_gates`](../Lorenz/Plugin/Lookup/Relink.lean) proves equal
admission for every grant. `Lookup.relink_quote` preserves the source
quote and call credits for all input lengths and arguments.
With `--same`, the delivery and lookup receipt
theorems also apply for matching input arities and host responses.

Lean checks these general theorems. Running the compiled checker still
trusts file loading, parsing, the compiler used to build it and its runtime.
`certify` replays the build against the supplied Wasm bytes. Execution also
depends on the engine and host.

Run `python3 -B experiments/review/booking/fit.py "$l"` to try all 64 pairs.
The [matrix](../experiments/review/booking/fit.py) accepts 12 of 64 pairs
ordinarily and 61 with `--fit`, keeping all 24 files unchanged. Of those,
56 also pass `--same`. A `?` means the checker could prove the budget but
could not establish matching offers. Each accepted pair fits one Wasm
page. The 244 guest runs check one sample at the grant and one step,
cell or frame short.

Three pairs fail for a concrete reason. Supplier 4 uses two scans.
With 24 copies of `[1,0,0]`, no holds and level one, its body uses 1,700
steps. Clients 3, 7 and 8 allow only 1,648, 1,568 and 1,696. These numbers
exclude the four steps the plugin charges outside the stream. The
[lower bound](../Proofs/BookingRefusals.lean) rules out every sound
repricing of this unchanged body under those three limits.

For the fourth handoff, the supplier validates every bin before
processing any. The original starts emitting before validation finishes.
[The proof for these two images](../Proofs/Booking.lean) establishes equal
outcomes under the same grant and host reply. It uses a
[general rule](../Lorenz/Stream/Precheck.lean) for moving validation ahead
of a scan. This is a separate Lean proof. The automatic checker can still
report an inconclusive result for these two implementations.
