// Run from the checkout or the unpacked download. See docs/OwnerAppend.md.
import {readFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner, prepareOwners} from '../../tools/owner.mjs'

const [copy, filter, resume] = process.argv.slice(2)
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

if (resume) {
  // Repeat the success, keeping the spare slot for a new reading.
  const first = append([dense([1,2,3]), dense([7,8])], [67,13,2])
  const next = loadOwner(readFileSync(resume), 'lib/append.lorlib',
    {name: 'appendAll', upto: 4096, length: 1, resume: 1})
  const step = prepareOwners([first.owner, dense([9])], first.regrant, [first.source])
  if (!step) throw Error('handoff denied')
  const last = next(step.owners, step.regrant)
  if (last.status !== 4 || last.offer.tag !== 'left') throw Error('append did not publish')
  console.log(JSON.stringify({
    dst: last.owner.read(), src: last.source.read(), remaining: last.regrant,
    usage: [first.offer.usage, step.usage, last.offer.usage].reduce(composeUsage),
    credits: first.spent + last.spent
  }))
}
