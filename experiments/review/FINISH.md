# When the decision comes at the end of a record

The [path](../../examples/plugins/paths.lor) and [sample](../../examples/plugins/bursts.lor)
filters can decide to keep a record only after seeing its suffix or
samples. A baseline [path filter](paths-rescan.lor) and
[sample filter](bursts-rescan.lor) rescan the input for each retained
record. A single scan with `finish` writes tentatively, then commits
or rewinds at the record boundary. The measured cost of work done
before a rewind remains in the receipt.

Run from the repository root with a built compiler.

```sh
python3 -B tests/plugin_records.py
python3 -B experiments/review/finish.py
```

## Sixteen records of sixteen bytes

The benchmark checks the complete published payload against a byte
reference for every case. Each row below gives source steps and peak
cells for the same 256 input bytes apart from the selection flags.
Retained records come first. The script also reports guest instruction
counts. Steps and instructions are distinct units.

| Filter | Retained | Rescan steps | One scan steps | Rescan cells | One scan cells |
| --- | ---: | ---: | ---: | ---: | ---: |
| Paths | 0 | 4,323 | 4,673 | 256 | 272 |
| Paths | 8 | 27,131 | 4,673 | 384 | 400 |
| Paths | 16 | 49,939 | 4,673 | 512 | 512 |
| Samples | 0 | 9,501 | 10,779 | 256 | 272 |
| Samples | 8 | 37,445 | 10,779 | 384 | 400 |
| Samples | 16 | 65,389 | 10,779 | 512 | 512 |

With no matches the baseline skips all rescans and wins. At eight
matches the one-pass filters use fewer steps. Their peak includes
scratch for a record discarded after the last match. An empty result
can require real scratch.

## Admission through 8,192 bytes

| Filter | Rescan steps | One scan steps | Rescan pages | One scan pages |
| --- | ---: | ---: | ---: | ---: |
| Paths | 872,710,163 | 204,817 | 4,097 | 1 |
| Samples | 1,678,270,493 | 573,467 | 4,097 | 1 |

These are certified ceilings. The old width rule charges an inner
scan of up to `n` words for each of up to `n` input positions, even
though a particular run emits at most `n`. That accounts for the
4,097 pages. A tighter proof of that baseline would reduce its page
count. It would still reread the input. The new programs have just
one emission per visit and need `n` scratch cells in addition to the
`n` input cells. Neither implementation establishes a wall-clock bound.
