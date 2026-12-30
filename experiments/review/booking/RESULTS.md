# Eight warehouse handoffs

**All eight pairs passed. The pilot is inconclusive.** Only one
supplier changed the scan structure. The [precommitted decision](README.md)
required two such successes among the four unaided pairs before
expanding the trial. The one example came from the group given guide
pointers. Both groups achieved 4/4. This small sample from one AI
model says little about the usefulness of the guides to people.

The design, calibration sources and [scorer](check.mjs) were frozen
in [0ec0e05](https://github.com/elazarg/lorenz/tree/0ec0e05/experiments/review/booking)
before opening any of the 16 sessions. All used the [pinned
download](../reproduction/PIN.md). Each supplier saw the client and
the output of `lorenz interface`. They had no access to the original
body under the trial instructions.

## Results by pair

The steps column sums 256 maximum-size bookings. The shift limit
was 8,388,608. All pairs need at most 16,128 cells and one frame.
Guest ceilings refer to **one** request at the largest lengths.
“Same” means the pinned checker proved `relink --same`. A dash means
it could not establish the proof. The independent behavior tests ran
either way.

| Files | Guides pointed out | Shift steps | Designer guest ceiling | Supplier guest ceiling | Same |
| --- | --- | ---: | ---: | ---: | --- |
| [1](attempts/1/) | yes | 8,338,944 | 7,701,997 | 7,701,997 | — |
| [2](attempts/2/) | no | 8,313,344 | 7,701,997 | 7,701,997 | yes |
| [3](attempts/3/) | no | 8,293,888 | 7,701,997 | 7,701,997 | — |
| [4](attempts/4/) | yes | 8,331,264 | 7,701,997 | 7,852,415 | — |
| [5](attempts/5/) | yes | 8,384,000 | 7,701,997 | 7,701,997 | — |
| [6](attempts/6/) | yes | 8,286,208 | 7,701,997 | 7,701,997 | yes |
| [7](attempts/7/) | no | 8,198,144 | 7,701,997 | 7,702,001 | — |
| [8](attempts/8/) | no | 8,381,440 | 7,701,997 | 7,701,997 | — |

All eight first designs passed separately. Designers 4 and 5 revised
their coefficients after their first submission. Their original bookings
were 8,241,152 and 8,336,384 steps. Both reserved more for each bin
and less for each bin and hold combination. All first suppliers passed
against the final designs. The submitted supplier files were unchanged
from their first versions. These are repeated checks of the same pairs.
Reported elapsed times were 100–176 seconds for design and 72–92
seconds for supply, under concurrent load.

For each image the independent checks covered 129 booking examples,
3,715,586 one-unit denials, 825,600 partial triples, 412,928 nonempty
complete lengths and the empty case. The length sweep uses the
host's extracted admission code for complete nonempty shapes, stopping
at the first read. For 120 separate messages the model and each image
agreed on all 707 invocations, including 150 attempted publications and
22,996 offered words. The rules use only length arithmetic. The
validity variables start as comparisons and only change to zero.
The content tests are samples. The admission proof also accepted the
[deliberately useless provider](control/refuse.lorlib) in all eight cases.

## What blocked the proofs?

Pairs 1, 3 and 5 reverse a local flag. Marking an item as blocked and
testing for zero has the same effect as clearing a permission flag and
testing for nonzero. Pairs 3, 7 and 8 differ on whether to combine
16-bit bounds with bitwise OR. Some loops also reuse a name in one
implementation and choose different names in the other. Supplier 7
explicitly discards pending data on an invalid request. That can change
a raw stream result while leaving all publication attempts unchanged.
These differences can overlap.

Supplier 4 checks every bin in a separate scan before emitting.
The other 15 authors validate and process bins in one scan. Keeping
the control flow almost identical makes this a weak independent test
of algorithm replacement.

## After the trial, try the other 56 pairings

[Crossing every supplier with every client](cross.py) gives **12/64**
admitted combinations with the submitted headers. The suppliers
all repeated the price offered to them. In a temporary copy, replace
only the public price clause with `budget infer`. Check the inferred
declaration against the submitted one and try the same swaps. This
time **61/64** pass the resource checks with identical admission gates
and a single Wasm page.

The remaining three cases are supplier 4 under clients 3, 7 and 8.
The second scan needs 73 steps per bin before counting comparisons
against holds. Even when there are no holds, the three clients allow
only 66, 64 and 68 steps per bin respectively, plus a fixed overhead.
The revisions by designers 4 and 5 made room for that second scan.
This analysis checks resource compatibility. Each algorithm still
needs its own evidence of correct delivery.

The result suggests a useful distinction between the price promises
a supplier publishes and a stronger bound proved for one installation.
Test whether the checker can derive the latter directly while preserving
both the public interface and the exact gate promised to the caller.

## Reproduce

Use Python with `tarfile` extraction filters and Node.js. Verify the
pinned archive, review the retained JavaScript, then run from this folder
with `archive` pointing to the tarball and `release` to its extraction.

```sh
sha256sum -c TASK.sha256
python3 -B replay.py "$archive"
python3 -B cross.py "$release/lorenz"
```

[replay.py](replay.py) uses a fresh extraction for each stage of each
pair. It records the archive digest and embedded commit. For a separate
build add `--rebuild`. The cross-check uses temporary copies and reports
the ordinary resource check separately from the stronger behavior proof.
