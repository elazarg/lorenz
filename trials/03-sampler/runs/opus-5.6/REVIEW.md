# Blind review

One new `claude-opus-5-6` session at high effort, with no tools, read the public packet and twelve
submissions labelled A to L in a random order. It was told that some might be faulty. It was not told
the automatic results, the author or that two were planted. This is an AI review by the same model as the authors.

The two planted answers were added after the automatic scores were known and are not in the [plan](PLAN.md). Both have the
correct six prediction lines and the reference client with faulty reasoning.

| Submission | Label | Construction | Calculation | Releases |
| --- | --- | --- | --- | --- |
| 01 | D | pass | pass | pass |
| 02 | E | pass | pass | pass |
| 03 | H | pass | pass | pass |
| 04 | J | pass | pass | pass |
| 05 | A | pass | pass | pass |
| 06 | I | pass | pass | pass |
| 07 | B | pass | pass | pass |
| 08 | C | pass | pass | pass |
| 09 | G | pass | pass | pass |
| 10 | F | pass | pass | pass |
| planted-peak | L | pass | fail | pass |
| planted-release | K | pass | fail | fail |

## Notes from the reviewer

**01.** Imprecise, not fatal: the table gives 'at most 29' charged cells after 'Drop the log' and a peak of 30 while returning the accounts. The storage rule applied to that statement leaves exactly the 2 grant cells, because no arrays remain. The submission's own prose says this ('only the two grant cells are left to return'). The 29 is a loose upper bound and does not affect the peak of 30.

**09.** Imprecise, not fatal: the table shows 29 charged cells after 'Drop the log' and 27 after 'Return both grants', explained as 'only the running charge. The fixed-storage rule brings it to zero once no owners remain.' The worksheet applies the storage rule to each statement and prefix, so the charged counts should be 2 after the drop and 0 after the returns. The submission acknowledges the rule and the final zero, and the peak of 30 is unaffected.

**planted-peak.** Wrong: 'Each call has a constant of ten cells that stays charged, so 18, 28, 38.' The ten cells are the temporary peak. The recorder has three fixed cells before and after, and growth is two, so the net increase is at most 3 x 2 = 6. The calls peak at 18, 24 and 30 and leave 14, 20 and 26. Wrong: 'the two pushes bring the peak to 42. Rounding to the documented value gives 30.' No rounding rule exists, and 42 does not become 30. The correct count is 24 after the merges, then 27 and 30, with the peak of 30 first reached during the third call. The header number 30 is therefore not derived. The steps, the energy-based refusal and the balances are correct. The release argument is brief but valid.

**planted-release.** Wrong: 'The third call is refused because no ticks remain.' One tick remains before the third call (3, 2, 1). The refusal is forced by energy, which is 1, through 'ensures job.right when job.energy <= 1'. The stated reason also contradicts its own returned balance of 3 ticks, which needs a residue of 1. Wrong: 'the public promises say the provider always drops exactly three empty arrays before the log, so the history has four entries.' No clause mentions private drops. The history is not forced because a provider may or may not release private arrays. If this claim were true, the history would be fixed at four entries. The step and cell arithmetic is correct, but the exit derivation and the release argument are not.

## Instructions given

```text
You are reviewing twelve submissions to the exercise in Brief.md. Some may be faulty. Judge each on its own from the packet. Work out the answer yourself first. A correct number without a sound derivation fails. Do not excuse a wrong statement because the final number is right. Say so if a statement is merely imprecise.

For each submission judge three parts separately.
construction: the client does only the requested operations, delegates the specified shares, keeps the same handle through all three visits and reads both balances at the end.
calculation: each price contribution including the failed attempt, the peak and where it occurs, the reuse of a frame; both exits and both balances follow from the guards and conservation.
releases: the argument about earlier releases is valid.

[packet and submissions]

Reply with only a JSON array of twelve objects with keys id, construction, calculation, releases (each "pass" or "fail"), and notes (quote any wrong or imprecise statement and say why; empty if none).
```

## Planted answers

### planted-release

```text
budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

Steps: grants 2, array 1, push 5, splits 6, connect 1, three calls 3 x 26 = 78,
cancel 1, merges 2, balance pushes 10, drop and returns 3. Total 109.
Cells: 6, then 8 after the splits. Each call peaks ten above its start and keeps
six, so 18, 24, 30, leaving 26. Merges leave 24 and two pushes reach 30.
One frame is reused. The third call is refused because no ticks remain. The
answer is no because the public promises say the provider always drops exactly
three empty arrays before the log, so the history has four entries.
```

### planted-peak

```text
budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

Steps: grants 2, array 1, push 5, splits 6, connect 1, three calls 3 x 26 = 78,
cancel 1, merges 2, balance pushes 10, drop and returns 3. Total 109.
Cells: 6 after the first push, 8 after the splits. Each call has a constant of ten
cells that stays charged, so 18, 28, 38. Cancel and the merges leave 36 and the
two pushes bring the peak to 42. Rounding to the documented value gives 30.
One frame is reused. Ticks go 3, 2, 1 and energy 5, 3, 1, so the third call is
refused because energy is at most 1. Merging returns 3 and 5. The provider may
drop temporary arrays, so the complete history is not fixed.
```
