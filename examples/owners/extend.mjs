// Run from the checkout or the unpacked download. See docs/OwnerAppend.md.
import {readFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner} from '../../tools/owner.mjs'

const [copy, filter] = process.argv.slice(2)
const append = loadOwner(readFileSync(copy), 'lib/append.lorlib',
  {name: 'appendAll', upto: 4096, length: 2})
const select = loadOwner(readFileSync(filter), 'examples/owners/extend.lorlib',
  {name: 'filterAppend', upto: 4096, length: 2, resume: 1})

for (const [fuel, cells] of [[27,12], [27,13], [67,13]]) {
  const pair = [dense([1,2,3]), dense([7,8])]
  const first = append(pair, [fuel,cells,2])
  const step = first.offer?.usage.steps
  console.log(JSON.stringify({
    fuel, cells, status: first.status, tag: first.offer?.tag,
    used: step && step.peak - step.refund, credits: first.spent
  }))
  if (first.offer?.tag !== 'left' || first.status !== 4) continue

  // Both returned handles, including the spare slot, fund the next call.
  const last = select([first.owner, first.source], [...first.regrant, 8])
  if (last.status !== 4) throw Error('filter did not publish')
  console.log(JSON.stringify({
    dst: last.owner.read(), src: last.source.read(), remaining: last.regrant,
    usage: composeUsage(first.offer.usage, last.offer.usage),
    credits: first.spent + last.spent
  }))
}
