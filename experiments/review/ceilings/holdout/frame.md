# Decode a frame

Implement the following function.

```c
static u32 decode(const u32 *wire, u32 n, u32 *out);
```

Read a single frame of 0–4,096 words. Each nonzero word is ordinary
payload, including 1. A pair `0,0` encodes one zero. The pair `0,1`
must end the frame exactly. A dangling zero, any other escape, a missing
end or any data after the end invalidates the whole input.

Return the decoded word count and write that many words in order to
`out`. For example, `42,0,0,7,0,1` yields `42,0,7` and returns 3.
The input `0,1` is valid and empty. Return `INVALID_COUNT` on invalid
input, in which case the output is ignored. The read-only wire and
writable output are separate, each with exactly `n` usable words.
The output may contain stale data on entry.

For local tests, the exported `input()` returns the wire's byte offset
in `memory`. Stage little-endian words, then call
`run(n, steps, cells, frames, calls)`.
