# Can a cheaper provider change the report?

A queue monitor accepts up to a week of one-minute readings. Supply a
nonempty series in exactly one reader and a positive threshold. Both
readings and threshold must fit 16 bits. The host authorizes a timeline,
a peak alarm, both in that order, or neither.

For readings [1, 7, 5, 11] and threshold 7, the timeline is
[1, 0, 7, 0, 11, 11]. The first word tags the report, ordinary minutes
become zero and the last word gives the highest qualifying value.
The compact alarm [0, 11] loses the timing and duration of the incident.

At **81 steps and 10 cells**, with one frame, one credit and consent
to either report, the host gets the following results.

| Client | Provider | Timeline steps | Alarm steps | Delivered |
| --- | --- | ---: | ---: | --- |
| Inherited | Original | 85 | 57 | Alarm |
| Inherited | Branch | 81 | 57 | Timeline |
| Fixed | Either | 85 | 57 | Alarm |

[The client](monitor.lor) names the readers by position. Even though the
[replacement](branch.lorlib) renames both, at lengths d and s the gates
stay at `12*d + 5*s + 37` steps and `2*d + s + 2` cells. The alarm
therefore still runs at 57 steps and 6 cells. Both binaries use two
fixed Wasm pages.

Only a denied gate permits the next authorized attempt. Invalid input,
missing credit and host refusal end the request. Refusal spends a credit.
A price contract cannot establish validation. The script also removes the
range check from a provider. It passes replacement with identical gates
and publishes [0, 65536] on a request the original rejects.

Run `python3 -B experiments/review/monitor/check.py` from the repository
root with the built checker and Node. The script compares source traces
with compiled, certified Wasm and also runs the independent meter when
`wasm2wat` is installed.
