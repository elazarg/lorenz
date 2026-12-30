import {execFileSync} from 'node:child_process'
import {copyFileSync, mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'

// Compile in a fresh directory so that the quoted include always names this supplier.
export function buildC(file) {
  const dir = mkdtempSync(join(tmpdir(), 'supplier-'))
  try {
    copyFileSync(new URL('frame.c', import.meta.url), join(dir, 'frame.c'))
    copyFileSync(file, join(dir, 'supplier.c'))
    execFileSync('clang', ['--target=wasm32', '-std=c11', '-O2', '-ffreestanding',
      '-fno-vectorize', '-fno-slp-vectorize', '-fno-unroll-loops', '-fno-jump-tables',
      '-Wall', '-Wextra', '-Werror', '-nostdlib', '-Wl,--no-entry,--strip-all,--export-memory',
      '-Wl,-z,stack-size=4096,--initial-memory=65536,--max-memory=65536',
      'frame.c', '-o', 'guest.wasm'], {cwd:dir})
    return readFileSync(join(dir, 'guest.wasm'))
  } finally { rmSync(dir, {recursive:true, force:true}) }
}
