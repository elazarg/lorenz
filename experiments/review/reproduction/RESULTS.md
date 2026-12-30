# Four authors using the same download

All four first submissions passed. Predictions made before coding
matched all 22 requested fields. This tests two narrowly specified
tasks on the [pinned Linux archive](PIN.md). The tasks, score and
controls were [fixed in advance](README.md).

| Submission | Fields | First | Final | First local pass | Submitted |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Feed 1](attempts/feed1/) | 5/5 | 820/820 | 820/820 | 24 s | 43 s |
| [Feed 2](attempts/feed2/) | 5/5 | 820/820 | 820/820 | 23 s | 47 s |
| [Client 1](attempts/client1/) | 6/6 | 29/29 | 29/29 | 25 s | 43 s |
| [Client 2](attempts/client2/) | 6/6 | 29/29 | 29/29 | 34 s | 36 s |

Elapsed times use the clock readings reported by each session to the
nearest second. The starts on 30 December 2026 were 17:13:49, 17:13:59,
17:14:05 and 17:14:12 UTC in table order. The first local check was
chosen by the author. No author reported an error or made a revision.
The prediction file preceded both code files in each extraction.
The first and final files match byte for byte. Each was scored separately
after all four sessions had finished, in a fresh extraction per author.

## What changed between the two packet readers?

| Full packet | Wasm bytes | Source steps | Cells | Frames | Guest operations |
| --- | ---: | ---: | ---: | ---: | ---: |
| Feed 1 | 470 | 540,688 | 40,960 | 1 | 860,225 |
| Feed 2 | 476 | 573,456 | 40,960 | 1 | 892,993 |

Both use named records, validate before filtering and stop on a bad
record. Feed 1 tests the masked bits directly. Feed 2 compares them
with 1 and 2. At the maximum input the second version reserves 32,768
more source steps and guest operations. These are ceilings. Both fit
32,768 input bytes and 8,192 output words in a single page.

### Follow-up on the current compiler

The pilot compiler could not prove the two unchanged stream bodies
interchangeable. A [proof about individual bits](../../../Lorenz/BitTest.lean)
now lets the replacement checker and Wasm optimizer treat both tests
alike. With its original declaration, Feed 2 still reserves 573,456
source steps. Its compiled ceiling falls to 860,225 guest operations
and its module to 470 bytes.

To compare admission at every length the caller must also fix a common
gate. [swap.py](swap.py) keeps both submitted bodies, sets a client
price of `70*rows(n,4) + 16` steps including publication and checks both
images under that client. Both fit one page and reserve 860,223 guest
operations. Run `python3 -B experiments/review/reproduction/swap.py .lake/build/bin/lorenz`
at the repository root. The pinned scores above remain unchanged.

## What did the pilot distinguish?

The downloads, referenced guides and tool interfaces sufficed for
these four AI submissions. Both dispatchers copied the grant and
audit and delegated the decisions to the two functions named in the
brief. Their logic is essentially identical. The feed authors also
converged on nearly identical code. A case count is a diagnostic,
and repeated tests of one program provide no new authors.

The sessions had fresh contexts, the same model and closely guided
tasks. There were no human participants and no comparison language.
The brief specified the behavior, including what happens on refusal.
Nothing here establishes that an author can discover a suitable
contract, prove a replacement or estimate a whole application's cost
without a worked example. An independent contract design task would
give more information than repeating either prompt.

## Reproduce all scores

Run from the repository root with `archive` set to the absolute path
of the [recorded tarball](PIN.md). The submissions are retained as
written. Review JavaScript before running it.

```sh
set -eu
trial=experiments/review/reproduction
(cd "$trial" && sha256sum -c TASK.sha256)
dir=$(mktemp -d)
for name in feed1 feed2 client1 client2; do
  dest="$dir/$name"
  mkdir "$dest"
  tar -xzf "$archive" --strip-components=1 -C "$dest"
  cp "$trial/attempts/$name/"* "$dest/"
  for version in first final; do
    node "$trial/check.mjs" "$dest" "${name%?}" "$version"
  done
done
```
