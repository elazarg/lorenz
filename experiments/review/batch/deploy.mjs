// The compiler checks each program. The worker's stronger delivery
// theorem is for particular images. Keep that binding across installs.
// run.py compares these images byte for byte with the Lean proof inputs.
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join, resolve} from 'node:path'
import {fileURLToPath} from 'node:url'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const fromRoot = path => resolve(root,path)
const sha256 = {
  decode:   '5f72d0d21dc4152ec778685711fe8f166db98d3d28ca47dcd957f40a6f7af136',
  original: '3aee9633ba53d1df57a05a15221bd8e0a45b99c078e2c130607cad94208a04b2',
  fast:     '9abac8ba6ab6f10ba6a10ee0463b6b48664a9e32d0bf0e573eb850a53fb8426a',
  rows:     'f77fdaa81360334591466a8239d237c29a23a74d9937ba9625f90ef5ff5dcd4b',
  append:   '50be2df23e1a86347d4d7ff2e8a8559b7f563f5e97d2371f8b04a9f3a0b6e9b1',
  slots:    'b45494a2033d6f20d6238554110f35c96e575ef2862d497c14bf7a20ddef6c36',
  window:   '702a7ddb86fc9ffd16ac593c4cd42020787f9498f66b5d2147cd7ac3de3fb4c4',
  quote:    '4777669d735b63f11e3fb000f15d5cbd2330d4d32cf1cda3e03e81a69490fe1d'
}

export function compileChecked(name, file, options) {
  const dir = mkdtempSync(join(tmpdir(), 'lorenz-batch-'))
  try {
    const src = fromRoot(file), wasm = join(dir, 'module.wasm')
    const flags = options.map(x => x.endsWith('.lorlib') ? fromRoot(x) : x)
    execFileSync(process.env.LORENZ || 'lorenz', ['compile', src, wasm, ...flags])
    const bytes = readFileSync(wasm)
    if (createHash('sha256').update(bytes).digest('hex') !== sha256[name])
      throw Error(name + ' image differs from the checked batch deployment')
    return {src, bytes, flags, options}
  } finally {
    rmSync(dir, {recursive:true, force:true})
  }
}
