import {writeFileSync} from 'node:fs'
import {buildC} from './c.mjs'

const bytes = buildC('supplier.c')
writeFileSync('sample-c.wasm',bytes)
console.log('Built C guest in',bytes.length,'bytes')
