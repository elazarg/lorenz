// Rebuild an archived source with the original suppliers compiler and a clean wrapper.
import {copyFileSync, mkdtempSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {pathToFileURL} from 'node:url'

export async function build(task, file) {
  if (!['frame','warehouse'].includes(task)) throw Error('unknown task')
  const dir = mkdtempSync(join(tmpdir(),'holdout-'))
  try {
    copyFileSync(new URL('../../suppliers/c.mjs',import.meta.url),join(dir,'c.mjs'))
    copyFileSync(new URL(task + '.c',import.meta.url),join(dir,'frame.c'))
    const {buildC} = await import(pathToFileURL(join(dir,'c.mjs')))
    return buildC(file)
  } finally {
    rmSync(dir,{recursive:true,force:true})
  }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  if (process.argv.length !== 5)
    throw Error('usage: node build.mjs frame|warehouse supplier.c guest.wasm')
  const [, , task, file, out] = process.argv
  writeFileSync(out,await build(task,file))
}
