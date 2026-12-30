The decoder scans once and uses constant local storage. Each payload
word consumes at least one input word, so the output count never exceeds
the number of words read. Only a final 0,1 returns a valid count.
On failure the output may hold a partial prefix, which the wrapper ignores.

The first draft built unchanged. Node tests against the compiled WebAssembly
passed all 349,525 inputs of length 0 through 9 over 0, 1, 2 and 0xffffffff.
Expected results came from independently encoding every payload that fit.
Further tests covered 4,096-word inputs, malformed endings, stale output,
grant and credit boundaries, and acceptance and refusal. The tests checked
the offered words, call count and input preservation. Longer inputs and
other word values were sampled.
