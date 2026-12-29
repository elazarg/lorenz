# Three readings from a two-channel sampler

Submit a Lorenz client and a prediction before running any tools on your
answer. Use the supplied `Interface.txt` and guides. You may edit text
and do arithmetic. Do not inspect implementations, other submissions
or scoring code, use an evaluator or get feedback before submission.

## Task

Use the methods of the sealed `Recorder` to record three pairs of
measurements. The host authorizes five `Ticks` and nine `Energy` units.
Only a share of each grant can leave the client. The provider can be
replaced at link time. Rely only on the published interface.

Write `client.lor` with a single `use "provider.lorlib";` and one named
pool. The scorer supplies the provider. Use an exact numeric header
with `steps`, `cells`, `frames` and `spends` in the order `Ticks` then
`Energy`. Leave `delivers` out of the header. State the data prediction
separately. Use no helpers or comments in this file.

1. Request the two grants in the order above. Create one array and
   push the literal 97.
2. Use `if split` to delegate three ticks, then five energy units
   out of the corresponding grants. Pass just those shares and the
   array to `connect`. If either split refuses, skip the session and
   merge back any share already obtained.
3. In the session, use `resume` once for each pair `(11,29)`, `(31,13)`,
   `(41,43)` in that order with literal arguments. After each call
   use `match` and keep the returned recorder in either case. Always
   attempt all three. Do not retry.
4. Use `cancel` to recover both shares and the log. Merge the residues
   into their original accounts, energy first.
5. Push each whole account's remaining balance onto the log, ticks
   first, using `.balance`. Drop the log and return the accounts.

Perform only these operations. Do not simulate the provider, write
its answers or hard-code the remaining balances.

## Prediction

Start `Prediction.md` with these six lines, replacing the placeholders.
Use plain decimal numbers, `left` or `right` for each exit, commas
without spaces between array words, and `yes` or `no` for the last line.

```text
budget STEPS CELLS FRAMES
exits FIRST SECOND THIRD
spent TICKS ENERGY
returned TICKS ENERGY
last ARRAY
complete ANSWER
```

Predict the exact *portable estimate* for the client, without rounding
up. Use those numbers for your header. Predict the last complete array
released. For `complete` answer whether the public promises force this
array to be the **entire** release history for every compatible provider.

After a blank line show your calculation. Explain where the peak occurs,
how the word arguments and unsuccessful call affect the bill, why the
outcomes follow from the clauses, how the two grants are conserved and
why your answer about all releases holds. We score the first version
with the original prediction.

## Guide order

Read `Pool.md` for syntax, `Quotas.md` for ownership, `Resumption.md`
for methods, `Postconditions.md` for promises and `Portable.md` for
the calculation. `Prices.md` gives the underlying price rules.
References outside this packet are optional background for after the
exercise. No outside files are needed.
