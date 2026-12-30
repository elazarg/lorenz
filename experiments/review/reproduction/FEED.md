# Read an instrument packet

Use the unpacked Lorenz release. Start with `docs/PluginRows.md` and
`docs/Plugins.md`. You may consult `docs/PluginFiles.md`. The packet
contains 0 through 32,768 **bytes**. Process it with a single Lorenz
plugin. The receiver can spare one WebAssembly memory page.

Each consecutive record has four bytes in this order.

| Byte | Meaning |
| --- | --- |
| 0 | Channel, 1 through 64 |
| 1 | Flags, 0 through 3 |
| 2 | Low byte of unsigned reading |
| 3 | High byte of unsigned reading |

Validate the channel and flags even if bit 0 of the flags is clear.
If bit 0 is clear the reading is absent. If bit 1 is set multiply the
16-bit reading by four. A present reading passes if its scaled value
is **at least** the plugin's single unsigned word argument.

Offer one array of words, in input order. Each passing reading contributes
one word, `channel * 16777216 + scaled value`. Repeated channels are
independent. A valid packet with no passing readings still offers an empty
array. Reject a partial final record or any bad field without contacting
the sink. No input may produce more than one offer.

## Predict first

Before writing the program or running the checker, write `prediction.json`
with exactly these keys. Assume the minimum scratch space for the stated
output shape, sufficient step and frame grants, one credit and an
accepting sink.

- `maxOutputWords` is the maximum output word count for this deployment.
- `endByte` is the exclusive end offset of the full output in memory.
- `cellsAt12` is the source cell grant for 12 bytes with room for the worst result.
- `sent` is the word array offered for the following input at threshold 256.
- `spentAfterBadTail` is the number of calls spent if you add the byte 7 to that input.

```text
2,1,0,1,   9,2,1,2,   2,3,64,0
```

## Deliver

Write a self-contained `feed.lor` at the archive root. Use `--byte-input`
and `--pages 1`. Save a copy in `first.lor` before any checker feedback.
You may use `./lorenz` and the packaged host to test and revise `feed.lor`.
Leave the prediction and first copy unchanged.
