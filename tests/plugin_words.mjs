// From the repository root, run LORENZ=.lake/build/bin/lorenz node tests/plugin_words.mjs
import assert from 'node:assert/strict'
import {execFileSync, spawnSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {loadCertified} from '../tools/plugin.mjs'

const src = 'examples/plugins/readings.lor'
const tmp = mkdtempSync(join(tmpdir(), 'lorenz-words-'))
const file = join(tmp, 'readings.wasm')
const cli = process.env.LORENZ
try {
  execFileSync(cli || 'lorenz', ['compile', src, file])
  const bytes = readFileSync(file)
  const lengths = [3], options = ['--pages', '1', '--words', '010,80']
  const any = loadCertified(bytes, src, lengths)
  const run = loadCertified(bytes, src, lengths, options)
  lengths[0] = 1
  options[3] = '0,0'
  assert.equal(any.quote.schema, 'lorenz.plugin.v1')
  assert.equal(run.quote.schema, 'lorenz.plugin.v2')
  assert.deepEqual(run.quote.words, [10, 80])
  assert.throws(() => { run.quote.words[0] = 0 }, TypeError)
  const {steps, cells, frames, calls} = run.quote.source
  const grants = [steps, cells, frames, calls]
  const args = [...grants, 10, 80]
  const input = [10, 11, 80]
  assert.equal(any(input, [...grants, 0, 81]).status, 4)
  assert.deepEqual(run(input, args).sent, input)
  assert.throws(() => run([10], args), /lengths differ/)
  for (const work of [0, steps]) {
    const unread = { get length() { assert.fail('reader inspected before word check') } }
    assert.throws(() => run(unread, [work, cells, frames, calls, 80, 10]), /word arguments differ/)
  }
  const guarded = { length: 3, get 0() { assert.fail('denial staged input') } }
  assert.equal(run(guarded, [0, ...args.slice(1)]).status, 0)
  const mutable = args.slice()
  const changed = [10, 11, 80]
  Object.defineProperty(changed, 0, {get() { mutable[4] = 99; return 10 }})
  assert.deepEqual(run(changed, mutable).sent, input)
  assert.throws(() => run(input, mutable), /word arguments differ/)

  const bind = csv => loadCertified(bytes, src, [3], ['--words', csv])
  assert.deepEqual(bind('0,4294967295').quote.words, [0, 0xffffffff])
  for (const csv of ['-', '', '0x1,2', '1,', '-1,2', '1, 2', '00000000001,2', '1,4294967296']) {
    assert.throws(() => bind(csv), /unsigned/)
  }
  assert.throws(() => loadCertified(bytes, src, [3], ['--words']), /missing argument/)
  assert.throws(() => loadCertified(bytes, src, [3], ['--words', '1,2', '--words', '1,2']), /duplicate/)
  const host = a => spawnSync(process.execPath, ['tools/plugin.mjs', file, input.join(','),
    ...a.map(String), '--certify', src, '--words', '10,80'], {encoding: 'utf8'})
  const ok = host(args)
  assert.equal(ok.status, 0, ok.stderr)
  assert.deepEqual(JSON.parse(ok.stdout).sent, input)
  assert.match(host(mutable).stderr, /word arguments differ/)

  // Replay well-formed responses to other requests, including a v1 downgrade.
  process.env.LORENZ = join(tmp, 'replay')
  for (const q of [any.quote, {...run.quote, lengths: [2]}, {...run.quote, words: [80, 10]}]) {
    writeFileSync(process.env.LORENZ, '#!/usr/bin/env node\nprocess.stdout.write(' +
      JSON.stringify(JSON.stringify(q)) + ')\n', {mode: 0o700})
    assert.throws(() => bind('10,80'), /invalid or unrepresentable/)
  }
  assert.throws(() => loadCertified(bytes, src, [3]), /invalid or unrepresentable/)
  console.log('Checked certified word snapshots, denials and quote binding')
} finally {
  if (cli === undefined) delete process.env.LORENZ
  else process.env.LORENZ = cli
  rmSync(tmp, {recursive: true, force: true})
}
