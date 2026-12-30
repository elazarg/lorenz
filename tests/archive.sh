#!/usr/bin/env bash
# Exercise the archive in isolation. No source checkout, Lean or npm required.
set -euo pipefail
archive=${1:?expected a Lorenz archive}
bundle=$(basename "$archive" .tar.gz)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
node=$(command -v node)
tar xzf "$archive" -C "$scratch"
cd "$scratch/$bundle"
rev=$(cat COMMIT)
if [[ -n ${2:-} ]]; then [[ $rev == "$2" ]]; fi
echo "Testing $bundle from $rev"
run_bundled() { env -i PATH=/usr/bin:/bin LORENZ=./lorenz "$@"; }

# Shipped targets still work offline. Omitted files and directories use this build's revision.
repo=https://github.com/elazarg/lorenz
grep -Fq '](docs/Plugins.md)' README.md
grep -Fq '](driver.mjs)' experiments/review/batch/README.md
grep -Fq "]($repo/blob/$rev/lean-toolchain)" README.md
grep -Fq "]($repo/tree/$rev/experiments/review/debits)" docs/Purchase.md
grep -Fq "]($repo/blob/$rev/experiments/review/lookup/README.md#asking-the-host-for-limits)" docs/PluginLookup.md

run_bundled ./lorenz explore examples/ingest.lor 7 > result.txt
grep -q '^cells=9\.\.10 draw=56 ' result.txt
# The entry text in Proofs.IngestFunding ships unchanged in each download.
run_bundled ./lorenz require examples/ingest.lor 56 2 | grep '^minimum cells=7 '
run_bundled ./lorenz require examples/ingest.lor 56 2 --drops 99 - 11,23,31 | grep '^minimum cells=9 '
run_bundled ./lorenz require examples/ingest.lor 50 2 --drops 99 - 11,23,31 | grep '^minimum cells=11 '
if run_bundled ./lorenz require examples/ingest.lor 45 2 --drops 99 - 11,23,31 > result.txt 2>&1; then
  echo "Unexpected delivery guarantee at 45 steps" >&2
  exit 1
fi
grep -q 'no sufficient minimum storage' result.txt
run_bundled ./lorenz check examples/telemetry.lor
run_bundled ./lorenz compile examples/ingest.lor ingest.wasm
run_bundled "$node" tools/run.mjs ingest.wasm 56 9 2

booking=experiments/review/booking
for pair in "$booking"/attempts/{1..8}; do
  test -s "$pair/design/client.lor"
  test -s "$pair/design/bins.lorlib"
  test -s "$pair/supply/swap.lorlib"
done
test -s "$booking/fit.py"
test -s "$booking/control/refuse.lorlib"
client="$booking/attempts/3/design/client.lor"
fit=(--replace "$booking/attempts/3/design/bins.lorlib" "$booking/attempts/2/supply/swap.lorlib" --fit --same --pages 1)
run_bundled ./lorenz compile "$client" restock.wasm "${fit[@]}"
run_bundled "$node" tools/plugin.mjs restock.wasm 17,7,3,18,5,2 --reader 18 246 11 1 1 10 \
  --certify "$client" "${fit[@]}" | grep -Fx '{"status":4,"sent":[17,6],"spent":1,"remaining":0}'
run_bundled "$node" tools/plugin.mjs restock.wasm 17,7,3,18,5,2 --reader 18 245 11 1 1 10 \
  --certify "$client" "${fit[@]}" | grep -Fx '{"status":0,"sent":null,"spent":0,"remaining":1}'

src=examples/plugins/receive.lor
run_bundled ./lorenz compile "$src" receive.wasm --pages 1
run_bundled ./lorenz certify "$src" receive.wasm --pages 1
run_bundled "$node" tools/plugin.mjs receive.wasm 42,0,0,7,0,1 59 12 1 1 |
  grep -Fx '{"status":4,"sent":[42,0,7],"spent":1,"remaining":0}'
run_bundled "$node" tools/plugin.mjs receive.wasm 42,0,0,7,0,1 58 12 1 1 |
  grep -Fx '{"status":0,"sent":null,"spent":0,"remaining":1}'
packed=examples/plugins/paths32.lor
run_bundled ./lorenz compile "$packed" paths.wasm --packed --pages 1
printf 'a.csv\0b.txt\0' > names
run_bundled "$node" tools/plugin.mjs paths.wasm --bytes names 317 24 1 1 778269558 \
  --write selected --certify "$packed" --packed --pages 1
printf 'a.csv\0' | cmp - selected

ints=examples/plugins/unvarint.lor
run_bundled ./lorenz compile "$ints" read.wasm --byte-input --pages 1
printf '\254\002\377\377\377\377\017' > encoded
run_bundled "$node" tools/plugin.mjs read.wasm --bytes encoded 307 14 1 1 \
  --write-u32le decoded --certify "$ints" --byte-input --pages 1
printf '\054\001\000\000\377\377\377\377' | cmp - decoded
run_bundled "$node" tools/plugin.mjs read.wasm 172,2,128 139 6 1 1 |
  grep -Fx '{"status":1,"sent":null,"spent":0,"remaining":1}'

alarm=examples/plugins/alarm-fallback.lor
run_bundled ./lorenz compile "$alarm" alarm.wasm --pages 1
run_bundled "$node" tools/plugin.mjs alarm.wasm 24,104,17,99 3992 8 1 2 80 4 \
  --decline primary --write alerts --certify "$alarm" --words 80,4 --pages 1 > delivery.json
printf '\000\001\003' | cmp - alerts
grep -q '"spent":2' delivery.json

test -s docs/PluginLookup.md
run_bundled ./lorenz compile examples/plugins/allowance.lor allowance.wasm --pages 1
run_bundled "$node" --input-type=module - <<'JS'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {loadCertified} from './tools/plugin.mjs'
const run = loadCertified(readFileSync('allowance.wasm'), 'examples/plugins/allowance.lor',
  [6], ['--words','4400','--pages','1','--request-ops','2234'])
const {steps,cells,frames,calls} = run.quote.source
assert.deepEqual([steps,cells,frames,calls], [1101,30,1,5])
const snapshot = new Map([[501,3500],[733,1200]])
const r = run([501,2500,733,1200,501,700], [steps,cells,frames,3,4400], {
  limits: key => snapshot.get(key) ?? null,
  publish: report => report.length === 6
})
assert.deepEqual(r.queries, [{key:501,value:3500},{key:733,value:1200}])
assert.deepEqual(r.sent, [501,3200,300,733,1200,0])
assert.deepEqual([r.status,r.spent,r.remaining], [4,3,0])
JS

run_bundled ./lorenz check experiments/review/request/packet.lor
run_bundled ./lorenz compile experiments/review/owners/cases.lorlib insert.wasm --owner insort_right --upto 4096
run_bundled ./lorenz compile examples/log/direct.lorlib append.wasm --owner appendSamples --upto 4096 --resume 2

run_bundled ./lorenz compile examples/owners/frame.lorlib frame.wasm --owner frame --upto 4096 \
  --replace lib/framing.lorlib examples/owners/framing-fast.lorlib
run_bundled "$node" --input-type=module - <<'JS'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner} from './tools/owner.mjs'
const insert = loadOwner(readFileSync('insert.wasm'), 'experiments/review/owners/cases.lorlib',
  {name: 'insort_right', upto: 4096, length: 3})
const append = loadOwner(readFileSync('append.wasm'), 'examples/log/direct.lorlib',
  {name: 'appendSamples', upto: 4096, resume: 2, length: 4})
const first = insert(dense([1,4,8]), [68,10,2,3])
const last = append(first.owner, [...first.regrant,2,17])
assert.deepEqual(last.owner.read(), [1,3,4,8,17,17])
assert.deepEqual(composeUsage(first.offer.usage,last.offer.usage).cells, {peak: 10, refund: 3})
const run = loadOwner(readFileSync('frame.wasm'), 'examples/owners/frame.lorlib', {
  name: 'frame', upto: 4096, length: 3,
  replace: [['lib/framing.lorlib', 'examples/owners/framing-fast.lorlib']]
})
const r = run(dense([42, 0, 7]), [93, 11, 2])
assert.equal(r.offer.tag, 'left')
assert.deepEqual(r.owner.read(), [42, 0, 0, 7, 0, 1])
assert.equal(r.spent, 1)
JS

run_bundled ./lorenz compile lib/append.lorlib join.wasm --owner appendAll --upto 4096 --pages 1
run_bundled ./lorenz compile examples/owners/extend.lorlib filter.wasm \
  --owner filterAppend --upto 4096 --pages 1 --resume 1
run_bundled ./lorenz compile lib/append.lorlib next.wasm \
  --owner appendAll --upto 4096 --pages 1 --resume 1
run_bundled "$node" examples/owners/extend.mjs join.wasm filter.wasm next.wasm > pair.txt
grep -Fq '"cells":12,"status":4,"tag":"right","used":22,"credits":1' pair.txt
grep -Fq '"cells":13,"status":1,"credits":0' pair.txt
grep -Fq '"dst":[1,2,3,7,8,8],"src":[7,8],"remaining":[0,13,2]' pair.txt
grep -Fq '"dst":[1,2,3,7,8,9],"src":[9],"remaining":[15,13,2]' pair.txt

test -s experiments/review/batch/README.md
run_bundled "$node" experiments/review/batch/installed.mjs
run_bundled "$node" experiments/review/batch/window.mjs
run_bundled "$node" experiments/review/batch/slots.mjs
run_bundled "$node" experiments/review/batch/supplier.mjs
run_bundled "$node" experiments/review/batch/providers.mjs > providers.json
grep -Fq '"compact":"original","fast":"fast","rows":"rows"' providers.json
run_bundled "$node" experiments/review/batch/replacement.mjs > replacement.json
grep -Fq '"installed":false' replacement.json
run_bundled "$node" experiments/review/batch/funded.mjs > batch.json
grep -Fq '"spent":5,"remaining":4,"audit":[777,1,0,501,3200,300,733,1200,0]' batch.json
