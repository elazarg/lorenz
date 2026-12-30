# Append one owned array to another

The [example host](../examples/owners/extend.mjs) has two arrays,
`dst = [1,2,3]` and `src = [7,8]`. It asks [`appendAll`](../lib/append.lorlib)
to copy every source word to the end of the destination. If the copy
succeeds it calls [`filterAppend`](../examples/owners/extend.lorlib)
on the returned pair to append just the readings at least 8.

Run this from the root of the [download or checkout](../README.md)
with Node.js installed.

```sh
if [ -x ./lorenz ]; then
  export LORENZ=./lorenz
else
  lake build lorenz
  export LORENZ=.lake/build/bin/lorenz
fi
dir=$(mktemp -d)
"$LORENZ" compile lib/append.lorlib "$dir/append.wasm" \
  --owner appendAll --upto 4096 --lengths 2 --pages 1
"$LORENZ" compile examples/owners/extend.lorlib "$dir/filter.wasm" \
  --owner filterAppend --upto 4096 --lengths 2 --pages 1 --resume 1
"$LORENZ" compile lib/append.lorlib "$dir/next.wasm" \
  --owner appendAll --upto 4096 --lengths 1 --pages 1 --resume 1
node examples/owners/extend.mjs "$dir/append.wasm" "$dir/filter.wasm" "$dir/next.wasm"
```

## Predict what one more cell does

Each row starts with a fresh pair and two frames. These grants pay for
the [owning procedure](Owners.md#keep-the-three-measures-separate).
The host funds each transport separately at its quoted price.

| Steps | Cells | Result of `appendAll` | Steps used | Credits spent |
| ---: | ---: | --- | ---: | ---: |
| 27 | 12 | `right`, both arrays unchanged | 22 | 1 |
| 27 | 13 | Procedure denied before publication | | 0 |
| 67 | 13 | `left`, destination becomes `[1,2,3,7,8]` | 34 | 1 |

The two dense arrays occupy seven cells including their headers.
Growing the destination doubles its capacity to six. That new block
must fit alongside both inputs, so the reservation needs 13 cells.

At 12 cells the procedure takes the refusal branch. It needs 27 steps
at the gate and refunds five. The host accepts the report of refusal,
giving status 4 with tag `right`. At 13 cells the reservation succeeds.
Completing the write needs seven additional steps. With only 27 steps
the guest returns status 1. Both original handles stay live.

## What a replacement must do

The [contract](Postconditions.md#joining-arrays) requires an exact
copy on the left exit, preservation on the right and an unchanged
source on both. A provider cannot simply refuse every request.

```v
ensures dst.left when dst.spare >= src.length && src.length <= 4294967295
```

For example, the destination with one spare slot returned below must
accept a one-word source in a funded call. A fresh dense destination
has no spare slots. The contract leaves its allocation decision open,
so the 12 and 13 cell outcomes above describe this implementation.

## Pass both results forward

In the third run, the first call leaves 33 steps and one spare slot.
The host passes the returned pair to the filter and supplies the
threshold as its last argument.

```js
const first = append([dense([1,2,3]), dense([7,8])], [67,13,2])
const last = select([first.owner, first.source], [...first.regrant, 8])
console.log(last.owner.read(), last.source.read())
console.log(composeUsage(first.offer.usage, last.offer.usage))
```

The filter appends 8 in the spare slot. Expect `[1,2,3,7,8,8]` and
`[7,8]`. The two procedure calls together consume 67 steps and peak
at 13 cells and two frames. Ten cells stay occupied. The two accepted
publications cost one credit each.

Only status 4 moves the handles. Pass two distinct fresh owners to a
fresh build, or two returned owners to a `--resume` build. The resume
bound applies to each owner's spare separately. To share one grant
across calls, keep both owners and use `regrant`. The
[composition proof](../Lorenz/Owner/Carry.lean) computes the footprint
of the whole result, including each live header exactly once.

## Keep the destination and change the source

The example repeats the successful append with 67 steps. This time it
releases `[7,8]` and stages `[9]`. The new reading fits in the spare slot.
Here `next` is the resumed build checked for one input word.

```js
const step = prepareOwners([first.owner, dense([9])], first.regrant, [first.source])
if (step === null) throw Error('handoff denied')
const last = next(step.owners, step.regrant)
const total = [first.offer.usage, step.usage, last.offer.usage].reduce(composeUsage)
```

Release costs one step. Staging a fresh array costs its length plus three
steps. This handoff costs five steps, takes no frames or call credits
and moves from ten live cells to nine. The resumed append costs 13 steps.
The combined receipt gives 52 steps, 13 peak cells and two frames.
The destination holds `[1,2,3,7,8,9]` and the caller has 15 steps left.

Pass **all** owners sharing the grant. Put what you keep and any fresh
inputs in the first list. Put discarded resident owners in the third
list. Each handle may occur only once. The host cannot detect an omitted
owner. The [handoff proof](../Lorenz/Owner/Handoff.lean) counts capacity
plus one header per resident array. Releasing first makes the required
peak the larger of the initial and final occupancies.

A short grant returns `null` and moves nothing. Success consumes every
listed handle, including the discarded ones. The returned handles are
ready for a `--resume` build. The grant and usage cover the logical
operation. JavaScript storage, copying and callbacks are host costs.

## What crosses the Wasm boundary

`--upto` bounds each initialized input length. `--lengths` fixes the
source reader length for a request quote. The guest never reads the
destination prefix. For two source words `appendAll` quotes 176 transport
steps, 12 cells, one frame and at most 408 Wasm instructions.

The [`extend-v1` translation](../Lorenz/Owner/ExtendCompile.lean) supports
a destination followed by an unchanged source, then any scalar parameters.
It measures a single stream and checks all return paths. The destination
can be plain or tagged. The source must retain its contents and spare
capacity. A failed reservation discards the tentative suffix.

For raw users the guest takes one reader, the four transport grants,
then the word arguments below. [`loadOwner`](../tools/owner.mjs) supplies
the lengths and spare counts from the actual handles.

| Build | Word arguments in order |
| --- | --- |
| Fresh | Fuel, cells, frames, destination length, procedure arguments |
| Resumed | Fuel, cells, frames, source spare, destination length, destination spare, procedure arguments |

The offer is the initialized suffix followed by the usual
[eight receipt words](Owners.md#inspect-the-wire) with tag 0, 1 or 2.
The host must keep the destination prefix and supply accurate metadata.
The transport bill excludes host storage and callback work. The
[deployment proof](../Lorenz/Owner/Deployment.lean) covers both data
and charges under these assumptions.
