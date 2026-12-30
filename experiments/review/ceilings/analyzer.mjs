// Counts run's own guest instructions through normal return, trap, or import.
// Import calls may return arbitrary values and all loads/global.get are havoc.
// Re-entry through a host callback is a different invocation and outside this quote.
const M = 2 ** 32, MAX = M - 1
const MAX_LENGTH = 65535, MAX_WORK = 4_000_000
class Unproved extends Error {}
function prove(b,why) { if (!b) throw new Unproved(why) }
function check(b, why = 'unsupported') { if (!b) throw new Error(why) }

// Reject unsupported binary syntax before analysis. Let a conforming validator
// check types, lexical targets and operand stacks independently.
function decode(bytes) {
  check(bytes instanceof Uint8Array && bytes.length <= 1_048_576,'expected <= 1 MiB of wasm')
  const b = new Uint8Array(bytes)
  check(WebAssembly.validate(b), 'bad wasm')
  let p = 8
  const byte = () => { check(p < b.length, 'end of bytes'); return b[p++] }
  function u() {
    let k = 0, shift = 0, c
    do { check(shift < 35); c = byte(); k += (c & 127) * 2 ** shift; shift += 7 } while (c & 128)
    return k
  }
  function signed() {
    let k = 0, shift = 0, c
    do { c = byte(); k |= (c & 127) << shift; shift += 7 } while (c & 128)
    return ((c & 64) && shift < 32 ? k | (-1 << shift) : k) >>> 0
  }
  function name() { const n = u(); p += n; return b.slice(p-n,p) }
  const many = f => { const n = u(); check(n <= 16384,'oversized vector'); return Array.from({length:n}, () => f()) }
  const type = () => { const x = byte(); check(x >= 124 && x <= 127); return x }
  let types, defs, run, start, stop
  const imports = []
  while (p < b.length) {
    const id = byte(), size = u(), end = p+size
    switch (id) {
      case 1: types = many(() => {
        check(byte() === 96)
        return {params:many(type), results:many(type)}
      }); break
      case 2: many(() => {
        name(); name()
        switch (byte()) {
          case 0: imports.push(types[u()]); break
          case 2: { const flags=u(); check(flags<=1); u(); if (flags) u(); break }
          case 3: type(); byte(); break
          default: check(false,'unsupported import')
        }
      }); break
      case 3: defs = many(u); break
      case 7: many(() => {
        const key = name(), kind = byte(), i = u()
        if (kind === 0 && key.length === 3 && key[0] === 114 && key[1] === 117 && key[2] === 110) run = i - imports.length
      }); break
      case 10:
        check(run >= 0, 'need defined export run')
        { let i=0; many(() => { const n=u(); if (i++===run) [start,stop]=[p,p+n]; p+=n }) }
        break
      case 0: case 4: case 5: case 6: case 9: case 11: case 12: p = end; break
      default: check(false, 'unsupported section')
    }
    check(p === end)
  }
  check(start && types[defs[run]].params[0] === 127, 'run must take an i32 length first')
  const params = types[defs[run]].params, nArgs = params.length
  p = start
  let nLocals = nArgs
  many(() => { nLocals += u(); type() })
  check(nLocals <= 256)
  const code = [], stack = []
  while (p < stop) {
    const op = byte(), i = code.length, ins = {op, i}
    if (op === 11 && !stack.length) break
    check(i < 32768 && stack.length <= 128, 'function too large')
    code.push(ins)
    switch (op) {
      case 2: case 3: case 4:
        check(byte() === 64, 'nonempty block type')
        ins.writes = new Set(); ins.latches = []; stack.push(ins)
        break
      case 5: ins.target=stack.at(-1); ins.target.alternate=i; break
      case 11: stack.pop().end = i; break
      case 12: case 13:
        ins.target = stack.at(-1-u())
        check(ins.target, 'branch out of function')
        if (ins.target.op === 3) ins.target.latches.push(i)
        break
      case 16: ins.sig = imports[u()]; check(ins.sig, 'only host calls'); check(ins.sig.params.length + ins.sig.results.length <= 64); break
      case 32: case 33: case 34: case 35: case 36:
        ins.arg = u()
        if (op === 33 || op === 34) for (const l of stack) l.writes.add(ins.arg)
        break
      case 65: ins.arg = signed(); break
      case 66: while (byte() & 128) {} break
      case 0: case 1: case 15: case 26: case 27: case 69: case 167: case 172: case 173: break
      default:
        if (op >= 40 && op <= 62) { check(u() < 64); u() }
        else check(op >= 70 && op <= 90 || op >= 103 && op <= 138, 'unsupported opcode 0x'+op.toString(16))
    }
  }
  check(p === stop && stack.length === 0)
  return {code, params, nLocals}
}

// Keep short affine forms modulo 2^32. A symbol is a distinct object with a
// fixed unsigned range. Erased or unsupported values are null (fresh arbitrary).
const form = (k, terms = []) => ({k, terms})
const value = k => form(k >>> 0)
const sym = (lo,hi) => lo === hi ? value(lo) : form(0, [[{lo,hi},1]])
const numeral = x => x && x.terms?.length === 0 ? x.k : undefined
const same = (a,b) => a === b || (numeral(a) !== undefined && numeral(a) === numeral(b))
function exact(n) { check(Number.isSafeInteger(n),'integer overflow'); return n }
function linear(a,b,m=1) {
  const t = new Map(a.terms)
  for (const [v,d] of b.terms) t.set(v, exact((t.get(v) ?? 0)+exact(d*m)))
  return form(exact(a.k+exact(b.k*m)), [...t].filter(([,d]) => d))
}
function add(a,b,m=1) {
  if (!a?.terms || !b?.terms) return null
  const x = linear(a,b,m)
  if (x.terms.length > 6 || x.terms.some(([,d])=>Math.abs(d)>2)) return null
  x.k >>>= 0
  return x
}
function raw(x) {
  let l=x.k, h=l
  for (const [v,d] of x.terms) {
    l = exact(l+exact(d*(d>0 ? v.lo : v.hi)))
    h = exact(h+exact(d*(d>0 ? v.hi : v.lo)))
  }
  check(Number.isSafeInteger(l) && Number.isSafeInteger(h), 'cost overflow')
  return [l,h]
}
function range(x) {
  if (!x) return [0,MAX]
  if (x.cmp) return [0,1]
  const [l,h]=raw(x)
  return Math.floor(l/M) === Math.floor(h/M) ? [l>>>0,h>>>0] : [0,MAX]
}
function joinVal(a,b) {
  if (same(a,b)) return a
  if (!a || !b) return null
  const [l,h]=range(a), [u,v]=range(b)
  return sym(Math.min(l,u),Math.max(h,v))
}
function join(a,b) {
  if (!a) return b
  check(!a.s.length && !b.s.length,'stack at join')
  return {l:a.l.map((v,i)=>joinVal(v,b.l[i])),s:[], ticks:form(Math.max(raw(a.ticks)[1],raw(b.ticks)[1]))}
}
function restrict(st,v,lo,hi) {
  if (lo>hi) return null
  if (lo===v.lo && hi===v.hi) return st
  const w={lo,hi}
  function replace(x) {
    if (!x) return x
    if (x.cmp) return sym(0,1)
    if (!x.terms.some(([u])=>u===v)) return x
    return form(x.k,x.terms.map(([u,d])=>[u===v?w:u,d]))
  }
  return {l:st.l.map(replace),s:[],ticks:replace(st.ticks)}
}
// Use x != 0 as the default test. Keep endpoint refinements on a single
// variable, including shifted and negated values interpreted modulo 2^32.
function assume(st,test,want) {
  let {cmp,a,b} = test?.cmp ? test : {cmp:71,a:test,b:value(0)}
  if (cmp === 70 || cmp === 71) {
    const eq = want === (cmp===70)
    const [al,ah]=range(a), [bl,bh]=range(b)
    if (ah < bl || bh < al) return eq ? null : st
    const d=add(a,b,-1)
    if (!d) return st
    if (!d.terms.length) return (d.k===0)===eq ? st : null
    if (d.terms.length!==1 || Math.abs(d.terms[0][1])!==1) return st
    const [[v,c]]=d.terms, target=(-d.k*c)>>>0
    if (target<v.lo || target>v.hi) return eq ? null : st
    if (eq) return restrict(st,v,target,target)
    return restrict(st,v,v.lo+(target===v.lo),v.hi-(target===v.hi))
  }
  // Unsigned lt, gt, le, ge. Normalize to a + strict <= b.
  let strict = Number(cmp===73 || cmp===75)
  if (cmp===75 || cmp===79) [a,b]=[b,a]
  if (!want) { [a,b]=[b,a]; strict=1-strict }
  const [al,ah]=range(a), [bl,bh]=range(b)
  if (al+strict>bh) return null
  function plain(x) {
    return x?.k===0 && x.terms.length===1 && x.terms[0][1]===1 ? x.terms[0][0] : null
  }
  const va = plain(a), vb = plain(b)
  if (va) return restrict(st,va,al,Math.min(ah,bh-strict))
  if (vb) return restrict(st,vb,Math.max(bl,al+strict),bh)
  return st
}
function calc(op,a,b) {
  if ((op===70 || op===71) && a?.cmp && numeral(b)===0) {
    if (op===71) return a
    // Negation pairs unsigned lt/ge and gt/le.
    if (a.cmp===70 || a.cmp===71) return {...a,cmp:141-a.cmp}
    return {...a,cmp:152-a.cmp}
  }
  if ([70,71,73,75,77,79].includes(op)) return {cmp:op,a,b}
  if (op>=70 && op<=90) return sym(0,1)
  if (op===106 || op===107) return add(a,b,op===106?1:-1)
  const l=numeral(a),r=numeral(b)
  if (l===undefined || r===undefined) {
    const [lo,hi]=range(a), [bl,bh]=range(b)
    if (op===118 && r!==undefined) return sym(lo>>>r,hi>>>r)
    if (op===116 && r!==undefined && hi*2**(r&31)<M) return sym((lo<<r)>>>0,(hi<<r)>>>0)
    if (op===108 && hi*bh<M) return sym(lo*bl,hi*bh)
    if (op===110 && bl>0) return sym(Math.floor(lo/bh),Math.floor(hi/bl))
    if (op===113) return sym(0,Math.min(hi,bh))
    if (op===112 && bh>0) return sym(0,Math.min(hi,bh-1))
    return null
  }
  switch(op) {
    case 108: return value(Math.imul(l,r))
    case 110: return r ? value(Math.floor(l/r)) : null
    case 112: return r ? value(l%r) : null
    case 113: return value(l&r)
    case 114: return value(l|r)
    case 115: return value(l^r)
    case 116: return value(l<<r)
    case 117: return value(l>>r)
    case 118: return value(l>>>r)
    default: return null
  }
}

// Match a single syntactic latch. The suffix is straight-line, has no label
// entries inside, and x is written only by its tee. All arbitrary exits are
// allowed. Successful backedges therefore decrease a positive u32 distance.
function recognize(code,loop) {
  if (loop.latches.length!==1) return
  const [end]=loop.latches
  if (code[end].op!==13) return
  const ops=(...pat) => end-pat.length>loop.i && pat.every((op,i)=>code[end-pat.length+i].op===op)
  let x, target, start, step
  if (ops(32,65,106,34)) {
    start=end-4; x=code[start].arg; step=-1
  } else if (ops(32,32,65,106,34,71)) {
    start=end-5; target=code[start-1].arg; x=code[start].arg; step=1
  } else if (ops(32,65,106,34,32,71)) {
    start=end-6; target=code[end-2].arg; x=code[start].arg; step=1
  } else return
  if (code[start+1].arg!==(step>>>0) || code[start+3].arg!==x || loop.writes.has(target)) return
  for (let j=loop.i+1;j<loop.end;j++) {
    const {op,arg}=code[j]
    if (op===3 || ((op===33 || op===34) && arg===x && j!==start+3)) return
  }
  // Longest path from loop head up to and including a successful backedge.
  const dist=new Map([[loop.i+1,0]])
  function extend(i,d) { dist.set(i,Math.max(dist.get(i)??0,d)) }
  for (let i=loop.i+1;i<end;i++) {
    if (!dist.has(i)) continue
    const {op,target}=code[i], d=dist.get(i)+(op!==11 && op!==5)
    if (op===4) extend((code[i].alternate ?? code[i].end)+1,d)
    if (op===5) { extend(target.end+1,d); continue }
    if (op===12 || op===13) {
      if (target.op!==3) extend(target.end+1,d)
      else check(target.i<loop.i)
    }
    if (op!==0 && op!==12 && op!==15) extend(i+1,d)
  }
  if (!dist.has(end)) return
  return {x,target,step,cost:dist.get(end)+1}
}

export function analyze(bytes,maxLength=512) {
  check(Number.isInteger(maxLength) && maxLength>=0 && maxLength<=MAX_LENGTH,'invalid maximum length')
  const {code,params,nLocals}=decode(bytes)
  for (const ins of code) if (ins.op===3) ins.pattern=recognize(code,ins)
  function interval(lower,upper,budget) {
    let high=0
    const first=budget.work
    const stats={}
    function body(lo,hi,entry) {
      const todo=new Map([[lo,entry]]), exits=new Map()
      function emit(pc,target,state) {
        if (!state) return
        const map=target<=pc || target>=hi ? exits : todo
        map.set(target,join(map.get(target),state))
      }
      for (let i=lo;i<hi;i++) {
        check(++budget.work <= MAX_WORK,'analysis limit')
        let st=todo.get(i)
        if (!st) continue
        todo.delete(i)
        const {op,arg,target,sig}=code[i], stack=st.s
        if (op!==11 && op!==5) {
          st.ticks=form(exact(st.ticks.k+1),st.ticks.terms)
          high=Math.max(high,raw(st.ticks)[1])
        }
        const pop=()=>{ check(stack.length,'underflow'); return stack.pop() }
        const empty=()=>check(!stack.length,'nonempty control stack')
        switch(op) {
          case 0: case 15: continue
          case 1: break
          case 2: case 11: empty(); break
          case 3:
            empty()
            for (const [to,out] of runLoop(code[i],st)) emit(i,to,out)
            i=code[i].end-1
            continue
          case 5: empty(); emit(i,target.end+1,st); continue
          case 4: case 12: case 13: {
            const g=op===12 ? null : pop()
            empty()
            const to=op===4 ? (code[i].alternate ?? code[i].end)+1 : target.op===3 ? target.i+1 : target.end+1
            if (op===12) { emit(i,to,st); continue }
            const a=assume(st,g,op!==4), b=assume(st,g,op===4)
            emit(i,to,a && {l:a.l.slice(),s:[],ticks:a.ticks})
            if (!b) continue
            st=b
            break
          }
          case 16: sig.params.forEach(pop); for (const _ of sig.results) stack.push(null); break
          case 26: case 36: pop(); break
          case 27: { pop(); const b=pop(),a=pop(); stack.push(joinVal(a,b)); break }
          case 32: stack.push(st.l[arg]); break
          case 33: st.l[arg]=pop(); break
          case 34: st.l[arg]=pop(); stack.push(st.l[arg]); break
          case 35: case 66: stack.push(null); break
          case 65: stack.push(value(arg)); break
          case 69: stack.push(calc(70,pop(),value(0))); break
          case 80: stack.push((pop(),sym(0,1))); break
          default:
            if (op>=40 && op<=53 || op>=103 && op<=105 || op>=121 && op<=123 || op>=167) { pop(); stack.push(null) }
            else if (op>=54 && op<=62) { pop(); pop() }
            else { const b=pop(),a=pop(); stack.push(calc(op,a,b)) }
        }
        emit(i,i+1,st)
      }
      return exits
    }
    function runLoop(loop,entry) {
      const p=loop.pattern, exits=new Map(), head=loop.i+1
      if (head===loop.end) return new Map([[loop.end,entry]])
      const info=(stats[loop.i]??={calls:0, iterations:0, max:0})
      info.calls++
      let trips=0
      function step() {
        const out=body(head,loop.end,entry)
        entry=out.get(head)
        for (const [to,s] of out) if (to!==head) exits.set(to,join(exits.get(to),s))
      }
      if (p) {
        const target=p.step===1 ? entry.l[p.target] : value(0)
        const remaining=()=>p.step===1 ? add(target,entry.l[p.x],-1) : entry.l[p.x]
        // A guard *inside* a loop may reject an initial distance of
        // zero. Execute that iteration before trying the summary again.
        if (range(remaining())[0]===0) {
          step()
          trips++
        }
        if (entry) {
          const rem=remaining()
          const [low,bound]=range(rem)
          prove(low>=1 && bound<=MAX_LENGTH+1, 'cannot prove loop '+loop.i+' distance '+[low,bound])
          // R is the unsigned distance at entry, t is the distance at an
          // arbitrary active iteration. Previous iterations cost <= c*(R-t).
          const t=sym(1,bound)
          const lifted=form(rem.k-M*Math.floor(raw(rem)[0]/M),rem.terms)
          entry.ticks=linear(entry.ticks,linear(lifted,t,-1),p.cost)
          if (entry.ticks.terms.length>16) entry.ticks=form(raw(entry.ticks)[1])
          for (const i of loop.writes) entry.l[i]=null
          entry.l[p.x]=p.step===1 ? add(target,t,-1) : t
          trips+=bound
          step()
        }
      } else while (entry) {
        prove(++trips<=MAX_LENGTH+1,'unproved loop '+loop.i)
        step()
      }
      info.max=Math.max(info.max,trips)
      info.iterations+=trips
      return exits
    }
    const l=Array.from({length:nLocals},(_,i)=>
      i===0 ? sym(lower,upper) : i>=params.length ? value(0) : params[i]===127 ? sym(0,MAX) : null)
    body(0,code.length,{l,s:[],ticks:value(0)})
    prove(high>0 && high<=MAX,'instruction ceiling too large')
    return {lo:lower,hi:upper,ops:high,work:budget.work-first,stats}
  }
  function valid(n) { check(Number.isInteger(n) && n>=0 && n<=maxLength,'invalid length') }
  function quote(n) { valid(n); return interval(n,n,{work:0}) }
  // Every successful bucket is a universal interval proof. A failure can
  // trigger bisection. Only return a result once all lengths are covered.
  function cover(lo,hi,geometric) {
    valid(lo); valid(hi); check(lo<=hi,'reversed range')
    const budget={work:0}, buckets=[]
    let ops=0
    function part(a,b) {
      try {
        const q=interval(a,b,budget)
        ops=Math.max(ops,q.ops)
        buckets.push(q)
      } catch (e) {
        if (!(e instanceof Unproved) || a===b) throw e
        const mid=(a+b)>>>1
        part(a,mid); part(mid+1,b)
      }
    }
    if (geometric) {
      for (let a=lo; a<=hi;) {
        const b=Math.min(hi,Math.max(a,2*a-1))
        part(a,b); a=b+1
      }
    } else part(lo,hi)
    return {lo,hi,ops,work:budget.work,buckets}
  }
  quote.range=(lo=0,hi=maxLength)=>cover(lo,hi,false)
  quote.batch=()=>cover(0,maxLength,true)
  return quote
}
