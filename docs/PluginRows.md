# Read and emit fixed-width records

Write the field names after an array parameter, in the order they
appear in the flat array. In [`rgba.lor`](../examples/plugins/rgba.lor),
`array pixels {r,g,b}` groups every three elements into one pixel.
The caller still passes six elements for two pixels.

```v
stream rgba(mut array out, array pixels {r,g,b}) returns word steps infer {
  let ok = 1;
  for p in pixels {
    if (p.r | p.g | p.b) > 255 { set ok = 0; break; }
    else { emit out p.r | (p.g << 8) | (p.b << 16) | 4278190080; }
  }
  return ok;
}

plugin rgba upto 28086 publish with quota(Calls);
```

Give each record 1 to 64 distinct fields. A record loop scans one
reader forward. You can nest scans and use `break`. Record readers
do not support reverse scans, limits, paired scans or indexed reads.

## Check the shape and price

Run these blocks in one shell at the root of the [download or checkout](../README.md)
with a prebuilt checker.

```sh
if [ -n "${LORENZ:-}" ]; then
  l=$LORENZ
elif [ -x ./lorenz ]; then
  l=./lorenz
else
  l=.lake/build/bin/lorenz
fi
p=examples/plugins
"$l" price "$p/rgba.lor" 6
"$l" run "$p/rgba.lor" 255,0,0,0,128,255 92 8 1 1
"$l" run "$p/rgba.lor" 255,0,0,0,128 54 6 1 1
"$l" target "$p/rgba.lor" --byte-input --pages 1
"$l" trace "$p/rgba.lor" --byte-input 255,0,0,0,128,255 92 8 1 1
```

The first run publishes two opaque pixels as `[4278190335,4294934528]`.
The second ends mid-pixel. After budget admission, the stream checks
**every record reader** before running its body. A partial record makes
the stream invalid even with `accept 1`. Here status 1 spends no credit.

In a budget, `rows(len(pixels),3)` counts complete triples, rounding
down. Use `rows(n,3)` for a bound based on the longest reader.
Keep `n` and named reader lengths in separate prices. The divisor
must be a positive word literal. Width counts emitted elements.
For six inputs this pass needs room for two outputs, so the plugin
requires eight cells.

With [`--byte-input`](PluginFiles.md#decode-bytes-into-full-words), the
28,086 reserved input bytes leave two padding bytes before word output
starts at byte 28,088. Padding costs no source cells. The last of
9,362 output pixels ends at byte 65,536. The [compiled example](../Proofs/RgbaBytes.lean)
proves that this is the largest image that fits this one-page layout.
The same proof establishes the channel order and alpha byte of every
published pixel.

## Label an output and look up a field

The [payments provider](../examples/plugins/allowance-rows.lorlib)
reads `array batch {payee,amount}`. In `for p at i in batch`, `i` is
the zero-based **record number**. Both `i` and the fields of `p` are
read-only within the loop. The provider compares record numbers to
group repeated payees in first-appearance order.

Declare `mut array dst {payee,total,limit}` and supply every label in
that order in each `emit`. Record outputs cannot use `finish` or `update`.

```v
emit dst {payee = p.payee, total = total, limit = 0};
```

The [client](../examples/plugins/allowance-rows.lor) names the key and
reply fields. The checker infers a stride of three. For each payee
the guest calls `limits(payee)` and writes the reply into `limit`.

```v
plugin groupPayments upto 512
  lookup limits key payee into limit upto 256
  then reportAllowance
  publish with quota(Calls);
```

```sh
"$l" price "$p/allowance-rows.lor" 6
"$l" trace "$p/allowance-rows.lor" 501,2500,733,1200,501,700 \
  577 24 1 3 4400 --lookup 501=3500,733=1200
"$l" check "$p/allowance-rows.lorlib" --against "$p/allowance.lorlib"
```

The quote reserves nine intermediate words for up to three records.
The [lookup](PluginLookup.md) adds 13 steps, one for the shape check
and four per possible record. Four credits cover three queries and
one publication. This batch has two distinct payees, so three credits
suffice to publish `[501,3200,300,733,1200,0]`.

When both ends of a handoff name fields, their names and order must
match. A [replacement](PluginReplacement.md) may rename array parameters
and add labels to an unlabeled interface, as the last command does.
It must preserve every declared field and its position. A numeric
lookup must still use the declared record width as its stride.
