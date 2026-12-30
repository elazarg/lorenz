# The one follow-up, separate analysis at each length

The [decision rule](DESIGN.md) gives the [frozen primary run](primary.jsonl)
an inconclusive result. All eight payment submissions received ceilings
below their paired deployment ceilings. Two of four fresh implementations
passed. The [independent run](bitvector.jsonl) has the same coverage.
The two new warehouse submissions compiled to one binary. Both methods
refused it, for different reasons.

After the trial we inspected the failures. The primary analysis exhausted
its work limit even on the interval `[2,3]`. That interval crosses the
first complete input triple. The compiled code masks the length and divides
by three. The analysis forgets the connection between the computed count
and the branch that skips the loop for fewer than three words. It can
consequently enter the body with a count of zero, and the loop's equality
test no longer guarantees progress towards the limit. Other failing
intervals include `[4,7]` and `[2048,4095]`. At the single length 9,600
the analysis returned 5,934,947, matching the largest observation. The
bit-vector method failed on an earlier loop over the hold list.

**One change.** Apply the primary method's existing single-length
analysis throughout the public length domain. Its four-million-position
limit now applies independently at each length, exactly as for payments.
The total work allowance can therefore be much larger. This trades
computation for removing uncertainty about the public input length alone.
Every other argument and the contents remain arbitrary. No cached results,
new loop rules, changed tests or changes to the bit-vector method.

[The script](single.py) checks the input hashes and stages a temporary
copy. It changes only the singleton threshold from 512 to the maximum
supported domain of 65,535. It labels records `single`. Follow the
[original setup](METHOD.md#running-the-comparison) and run

```sh
python3 -B single.py controls
python3 -B single.py control
python3 -B single.py score
```

Report the same coverage, costs and controls, including elapsed analysis
time. Keep both original scores. Any improvement on the two warehouse
submissions is a result on **one known program**. Check it on genuinely
new examples before generalizing. No further repair on this trial.
