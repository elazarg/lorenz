The decoder reserves the final pair for `0,1` and scans the preceding
words once. Each zero must consume another zero within that prefix.
Each output consumes at least one input word, so the output fits in
the supplied buffer. The scan uses constant local storage. Invalid
frames can leave a partial result that the wrapper ignores.

The supplied build succeeded. A Node host checked the WebAssembly
against a forward escape parser on all 349,525 sequences of length
0 through 9 over {0, 1, 2, 4294967295}, plus 500 generated frames
and their edited variants. Additional cases covered the 4096-word
limit, oversized input, grant checks, call credit, acceptance and
refusal. All 350,609 runs passed, including checks on the input,
return status, offer count and published words. Longer inputs were
sampled only.
