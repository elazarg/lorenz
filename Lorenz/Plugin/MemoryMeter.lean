import Lorenz.Plugin.Deployment

/-!
# Instruction visits in the linear-memory pass

Follow the actual cursor, memory access and branch decisions. A scan
enters its block and loop once. The back edge resumes at the exit test.
Delimiters, instance initialization and host work are free. Costs apply
to nontrapping executions and include the guest call instruction.
-/
namespace Lorenz.Plugin.Memory
open Wasm (Word Env Cost)

private def zero : Cost := ⟨0,0,0⟩

private def chain (a : Option Machine × Cost) (k : Machine → Option Machine × Cost) :
    Option Machine × Cost :=
  match a.1 with
  | none => a
  | some m =>
    let b := k m
    (b.1,appendCost a.2 b.2)

/-- Constant, set, block, loop. -/
private def startScan : Cost := ⟨4,1,2⟩

/-- Two gets, unsigned comparison, conditional exit. -/
private def test (c : Cost) := appendCost c ⟨4,2,2⟩

/-- Address, load and set precede the body. The two scan labels
remain live until the last test. An increment and branch come last. -/
private def visit (c b : Cost) :=
  let read := appendCost (test c) ⟨5,2,2⟩
  let body := appendCost read {b with control := b.control + 2}
  appendCost body ⟨5,2,2⟩

/-- Compute the byte address, leave it below the scalar expression,
then store the result and increment the count. -/
private def emit (e : Cost) :=
  appendCost (appendCost ⟨3,2,0⟩ {e with stack := 1 + e.stack}) ⟨5,2,0⟩

private def loopMeter (p : Plan) (a : Access) (cur dst : Nat)
    (body : Machine → Option Machine × Cost) : Nat → Machine → Cost → Option Machine × Cost
  | 0, m, c => (if (m.env cur).toNat ≥ (m.env 0).toNat then some m else none, test c)
  | k+1, m, c =>
    if (m.env cur).toNat ≥ (m.env 0).toNat then (some m,test c)
    else
      match m.load p a cur with
      | none => (none,test c)
      | some v =>
        let b := body (m.set dst v)
        match b.1 with
        | none => (none,b.2)
        | some t => loopMeter p a cur dst body k (t.inc cur) (visit c b.2)

def executeMeter (p : Plan) (a : Access) : Code → Nat → Machine → Option Machine × Cost
  | .skip, _, m => (some m,zero)
  | .set i e, cur, m => (execute p a (.set i e) cur m,(e.spent m.env).unary)
  | .emit e, cur, m => (execute p a (.emit e) cur m,emit (e.spent m.env))
  | .finish e, cur, m =>
    (execute p a (.finish e) cur m,(e.spent m.env).enter ⟨2,1,0⟩)
  | .seq x y, cur, m => chain (executeMeter p a x cur m) (executeMeter p a y cur)
  | .branch e x y, cur, m =>
    let testCost := e.spent m.env
    match e.eval m.env with
    | none => (none,testCost)
    | some v =>
      let b := if v = 0 then executeMeter p a y cur m else executeMeter p a x cur m
      (b.1,testCost.enter b.2)
  | .scan i b, cur, m =>
    loopMeter p a cur i (executeMeter p a b (cur+1)) (m.env 0).toNat (m.set cur 0) startScan

def meter (p : Plan) (m : Machine) (a : Access := {}) : Option Machine × Cost :=
  executeMeter p a p.body p.first m

private theorem loopMeter_loop (p : Plan) (a : Access) (cur dst : Nat)
    (body : Machine → Option Machine × Cost) (k : Nat) (m : Machine) (c : Cost) :
    (loopMeter p a cur dst body k m c).1 = loop p a cur dst (fun t => (body t).1) k m := by
  induction k generalizing m c with
  | zero => rfl
  | succ k ih =>
    rw [loopMeter,loop]
    split
    · rfl
    cases h : m.load p a cur with
    | none => rfl
    | some v =>
      simp only [bind,Option.bind_some]
      cases hr : (body (m.set dst v)).1 with
      | none => rfl
      | some t => exact ih _ _

theorem executeMeter_execute (p : Plan) (a : Access) (b : Code) (cur : Nat) (m : Machine) :
    (executeMeter p a b cur m).1 = execute p a b cur m := by
  induction b generalizing cur m with
  | skip | set | emit | finish => rfl
  | seq x y hx hy =>
    simp only [executeMeter,chain,hx,hy,execute]
    cases h : execute p a x cur m <;> simp [h,hx]
  | branch e x y hx hy =>
    cases h : e.eval m.env with
    | none => simp [executeMeter,h,execute]
    | some v =>
      simp [executeMeter,execute,h]
      split <;> simp [hx,hy]
  | scan i b ih => simp [executeMeter,loopMeter_loop,ih,execute]

theorem meter_run (p : Plan) (m : Machine) (a : Access := {}) :
    (meter p m a).1 = run p m a := executeMeter_execute ..

private theorem spent_eq {slots : Nat} {e : Wasm.Expr} (safe : readsBelow slots e = true)
    {w w' : Env} (same : ∀ i, i < slots → w i = w' i) : e.spent w = e.spent w' := by
  induction e with
  | const | get => rfl
  | eqz _ ih => rw [Wasm.Expr.spent,Wasm.Expr.spent,ih safe]
  | bin _ _ _ hx hy =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp safe
    rw [Wasm.Expr.spent,Wasm.Expr.spent,hx x,hy y]
  | select _ _ _ hx hy hz | branch _ _ _ hx hy hz =>
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    rw [Wasm.Expr.spent,Wasm.Expr.spent,hx a,hy b,hz c] <;> rw [eval_eq a same]

/-- The logical meter reserves the final test on entry. Moving that test
across one visit leaves both high-water marks unchanged. -/
private theorem test_visit (c b : Cost) :
    test (visit c b) = appendCost (test c) ⟨14+b.ops,b.stack,b.control+2⟩ := by
  simp only [test,visit,appendCost]
  congr 1 <;> omega

private theorem emit_eq (c : Cost) :
    emit c = ⟨c.ops + 8,max 2 (1+c.stack),c.control⟩ := by
  simp only [emit,appendCost]
  congr 1 <;> omega

-- Expose the fold used by Code.meter so the induction can start after
-- any number of visits, with the cost of the prefix already accrued.
private def logicalStep (xs : List Word) (i : Nat) (b : Code) (c : Option State × Cost) (v : Word) :=
  match c.1 with
  | none => c
  | some s =>
    let r := b.meter xs (s.write i v)
    (r.1,appendCost c.2 ⟨14+r.2.ops,r.2.stack,r.2.control+2⟩)

private theorem logicalScan (xs : List Word) (i : Nat) (b : Code) (s : State) :
    (Code.scan i b).meter xs s = xs.foldl (logicalStep xs i b) (some s,test startScan) := rfl

private theorem logicalSeq (xs : List Word) (x y : Code) (s u : State)
    (ok : x.eval xs s = some u) :
    ((x.seq y).meter xs s).2 = appendCost (x.meter xs s).2 (y.meter xs u).2 := by
  change (match (x.meter xs s).1 with
    | none => x.meter xs s
    | some v =>
      let b := y.meter xs v
      (b.1,appendCost (x.meter xs s).2 b.2)).2 = _
  rw [Code.meter_eval,ok]

/-- The memory proof supplies success and the final output. To compare
instruction visits we only need the values that can affect control:
the initialized reader, mapped locals and enclosing cursors. -/
private structure Reader where
  p : Plan
  xs : List Word
  reserved : 5 ≤ p.slots
  size : xs.length ≤ p.limit
  address : p.limit < 2^30
  pages : p.pages ≤ 65536
  room : p.limit ≤ p.pages * 16384

private structure Same (d : Reader) (s : State) (m : Machine) : Prop where
  locals : ∀ j, j < d.p.slots → m.env j = s.env j
  length : (m.env 0).toNat = d.xs.length
  input : Contains m.mem 0 d.xs

private def Cursors (d : Reader) (cur : Nat) (m t : Machine) : Prop :=
  ∀ j, d.p.first ≤ j → j < cur → t.env j = m.env j

private def Coupled (d : Reader) (a : Access) (cur : Nat) (b : Code) : Prop :=
  ∀ {s r : State} {m t : Machine}, Same d s m → b.eval d.xs s = some r →
    execute d.p a b cur m = some t →
    Same d r t ∧ Cursors d cur m t ∧
      (executeMeter d.p a b cur m).2 = (b.meter d.xs s).2

variable {d : Reader} {a : Access} {cur : Nat} {s : State} {m t : Machine}

private theorem Same.set (h : Same d s m) {i : Nat} (valid : 5 ≤ i ∧ i < d.p.slots) (v : Word) :
    Same d (s.write i v) (m.set i v) where
  locals j hj := by simp [Machine.set,Wasm.store,h.locals j hj]
  length := by simp [Machine.set,Wasm.store,show 0 ≠ i by omega,h.length]
  input := h.input

private theorem Same.cursor (h : Same d s m) (high : d.p.slots < cur) (v : Word) :
    Same d s (m.set cur v) where
  locals j hj := by simp [Machine.set,Wasm.store,show j ≠ cur by omega,h.locals j hj]
  length := by simp [Machine.set,Wasm.store,show 0 ≠ cur by omega,h.length]
  input := h.input

private theorem Same.emit (h : Same d s m) {v : Word} (ok : m.emit d.p a v = some t) :
    Same d {s with sink := s.sink.push v} t ∧ Cursors d cur m t := by
  have reserve := d.reserved
  unfold Machine.emit at ok
  obtain ⟨i,loc,write⟩ := Option.bind_eq_some_iff.mp ok
  have beyond : d.p.limit ≤ i := by
    by_cases fits : byteAddress d.p.limit (m.env d.p.slots) + 4 ≤ d.p.pages * 65536
    · rw [index,ite_eq_left fits,Option.some.injEq] at loc
      rw [← loc]
      unfold byteAddress
      omega
    · rw [index,ite_eq_right fits] at loc
      contradiction
  split at write <;> cases write
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    simp [Machine.inc,Machine.set,Wasm.store,Nat.ne_of_lt hj,h.locals j hj]
  · simp [Machine.inc,Machine.set,Wasm.store,show 0 ≠ d.p.slots by omega,h.length]
  · intro j w seen
    have := (List.getElem?_eq_some_iff.mp seen).choose
    have size := d.size
    change Wasm.store m.mem i v (0+j) = w
    rw [Wasm.store,ite_eq_right (by omega),h.input j w seen]
  · intro j hj _
    have := count_lt_first d.p
    simp [Machine.inc,Machine.set,Wasm.store,show j ≠ d.p.slots by omega]

private theorem Same.settle (h : Same d s m) (mark : d.p.body.needsMark = true) (v : Word) :
    Same d {s with sink := s.sink.finish v} (m.settle d.p v) ∧
      Cursors d cur m (m.settle d.p v) := by
  have reserve := d.reserved
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    rw [Machine.settle_env _ _ _ (by omega) (by omega)]
    exact h.locals j hj
  · rw [Machine.settle_env _ _ _ (by omega) (by omega),h.length]
  · rw [Machine.settle_mem]
    exact h.input
  · intro j hj _
    have := mark_lt_first mark
    exact Machine.settle_env _ _ _ (by omega) (by omega)

private theorem load_word (same : Same d s m) {v x : Word}
    (hit : d.xs[(m.env cur).toNat]? = some x) (read : m.load d.p a cur = some v) : v = x := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have size := d.size
  have room := d.room
  have loc := (address_exact (base := 0) (i := m.env cur) d.pages (by omega)).word
  simp only [Machine.load,loc,bind,Option.bind_some] at read
  split at read <;> cases read
  exact same.input _ _ hit

private theorem loop_cost {i : Nat} {b : Code} (high : d.p.first ≤ cur)
    (valid : 5 ≤ i ∧ i < d.p.slots) (body : Coupled d a (cur+1) b)
    (rest : List Word) {s r : State} {m t : Machine} (known : Same d s m)
    (size : (m.env cur).toNat + rest.length = d.xs.length)
    (remaining : d.xs.drop (m.env cur).toNat = rest)
    (logical : visits i (b.eval d.xs) rest s = some r)
    (physical : loop d.p a cur i (execute d.p a b (cur+1)) rest.length m = some t)
    (c : Cost) :
    Same d r t ∧ Cursors d cur m t ∧
      (loopMeter d.p a cur i (executeMeter d.p a b (cur+1)) rest.length m c).2 =
        (rest.foldl (logicalStep d.xs i b) (some s,test c)).2 := by
  induction rest generalizing s m c with
  | nil =>
    have done : (m.env cur).toNat ≥ (m.env 0).toNat := by
      rw [known.length]
      exact Nat.le_of_eq size.symm
    rw [List.length_nil,loop,ite_eq_left done] at physical
    cases logical
    cases physical
    exact ⟨known,fun _ _ _ => rfl,rfl⟩
  | cons x xs ih =>
    have count := count_lt_first d.p
    rw [List.length_cons] at size
    have more : ¬(m.env cur).toNat ≥ (m.env 0).toNat := by rw [known.length]; omega
    simp only [List.length_cons,loop,ite_eq_right more,bind] at physical
    obtain ⟨v,read,tail⟩ := Option.bind_eq_some_iff.mp physical
    have hit : d.xs[(m.env cur).toNat]? = some x := by rw [← List.head?_drop,remaining]; rfl
    obtain rfl := load_word known hit read
    obtain ⟨w,step,finish⟩ := Option.bind_eq_some_iff.mp tail
    rw [visits] at logical
    obtain ⟨u,head,rest⟩ := Option.bind_eq_some_iff.mp logical
    obtain ⟨current,kept,paid⟩ := body (known.set valid _) head step
    have same : w.env cur = m.env cur := by
      rw [kept cur high (Nat.lt_succ_self _)]
      simp [Machine.set,Wasm.store,show cur ≠ i by omega]
    have next : ((w.inc cur).env cur).toNat = (m.env cur).toNat + 1 := by
      have := d.size
      have := d.address
      simp only [Machine.inc,Machine.set,Wasm.store,ite_true,same]
      exact increment_exact (by omega)
    have inc : Same d u (w.inc cur) := current.cursor (by omega) _
    have rest' : d.xs.drop ((w.inc cur).env cur).toNat = xs := by
      rw [next,← List.tail_drop,remaining,List.tail_cons]
    obtain ⟨result,stable,total⟩ := ih inc (by omega) rest' rest finish
      (visit c (b.meter d.xs (s.write i v)).2)
    refine ⟨result,?_,?_⟩
    · intro j lo hi
      rw [stable j lo hi]
      simp [Machine.inc,Machine.set,Wasm.store,show j ≠ cur by omega,
        kept j lo (by omega),show j ≠ i by omega]
    · simp only [List.length_cons,loopMeter,ite_eq_right more,read,executeMeter_execute,step,
        paid,total,List.foldl_cons,logicalStep,Code.meter_eval,head,test_visit]

private theorem coupled (d : Reader) (a : Access) (cur : Nat) (b : Code)
    (safe : b.scoped d.p.slots = true) (high : d.p.first ≤ cur)
    (marked : b.needsMark = true → d.p.body.needsMark = true) : Coupled d a cur b := by
  have count := count_lt_first d.p
  induction b generalizing cur with
  | skip =>
    intro s r m t h src dst
    cases src
    cases dst
    exact ⟨h,fun _ _ _ => rfl,rfl⟩
  | set i e =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    intro s r m t h src dst
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp src
    rw [execute,eval_eq safe.2 h.locals,value] at dst
    cases dst
    refine ⟨h.set safe.1 v,?_,?_⟩
    · intro j hj _
      simp [Machine.set,Wasm.store,show j ≠ i by omega]
    · simp only [executeMeter,Code.meter,spent_eq safe.2 h.locals]
  | emit e =>
    have read : readsBelow d.p.slots e = true := safe
    intro s r m t h src dst
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp src
    rw [execute,eval_eq read h.locals,value,Option.bind_some] at dst
    obtain ⟨ht,kept⟩ := h.emit (cur := cur) dst
    refine ⟨ht,kept,?_⟩
    rw [executeMeter,Code.meter,spent_eq read h.locals]
    exact emit_eq _
  | finish e =>
    have read : readsBelow d.p.slots e = true := safe
    intro s r m t h src dst
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp src
    rw [execute,eval_eq read h.locals,value] at dst
    cases dst
    obtain ⟨ht,kept⟩ := h.settle (cur := cur) (marked rfl) v
    refine ⟨ht,kept,?_⟩
    simp only [executeMeter,Code.meter,spent_eq read h.locals]
  | seq x y hx hy =>
    simp only [Code.needsMark,Bool.or_eq_true,or_imp] at marked
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    intro s r m t h src dst
    obtain ⟨u,one,two⟩ := Option.bind_eq_some_iff.mp src
    obtain ⟨v,first,last⟩ := Option.bind_eq_some_iff.mp dst
    obtain ⟨hu,kx,px⟩ := hx cur left high marked.1 h one first
    obtain ⟨hr,ky,py⟩ := hy cur right high marked.2 hu two last
    refine ⟨hr,fun j lo hi => (ky j lo hi).trans (kx j lo hi),?_⟩
    simp only [executeMeter,chain,executeMeter_execute,first,px,py,logicalSeq _ _ _ _ _ one]
  | branch e x y hx hy =>
    simp only [Code.needsMark,Bool.or_eq_true,or_imp] at marked
    simp only [Code.scoped,Bool.and_eq_true] at safe
    obtain ⟨⟨read,left⟩,right⟩ := safe
    intro s r m t h src dst
    obtain ⟨v,value,taken⟩ := Option.bind_eq_some_iff.mp src
    simp only [execute,eval_eq read h.locals,value,bind,Option.bind_some] at dst
    simp only [executeMeter,Code.meter,spent_eq read h.locals,eval_eq read h.locals,value]
    by_cases zero : v = 0
    · simp only [ite_eq_left zero] at taken dst ⊢
      obtain ⟨hr,kept,paid⟩ := hy cur right high marked.2 h taken dst
      exact ⟨hr,kept,congrArg _ paid⟩
    · simp only [ite_eq_right zero] at taken dst ⊢
      obtain ⟨hr,kept,paid⟩ := hx cur left high marked.1 h taken dst
      exact ⟨hr,kept,congrArg _ paid⟩
  | scan i body ih =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    intro s r m t h src dst
    have init : (m.set cur 0).env cur = 0 := by simp [Machine.set,Wasm.store]
    rw [execute,h.length] at dst
    obtain ⟨hr,kept,paid⟩ := loop_cost (b := body) high safe.1
      (ih (cur+1) safe.2 (by omega) marked) d.xs (h.cursor (by omega) 0)
      (by rw [init]; simp) (by rw [init]; simp) src dst startScan
    refine ⟨hr,?_,?_⟩
    · intro j lo hi
      rw [kept j lo hi]
      simp [Machine.set,Wasm.store,Nat.ne_of_lt hi]
    · rw [executeMeter,h.length,logicalScan]
      exact paid

/-- The operand expressions and all selected branches agree even when
the physical count, checkpoint and cursors differ from unused logical locals. -/
theorem meter_spent {e : Entry} (c : Prepared e) (xs args : List Word)
    (steps cells frames calls : Word) (mem : Words) {a : Access} {r : State} {out : Machine}
    (size : xs.length ≤ e.limit) (loaded : Contains mem 0 xs)
    (logical : c.plan.body.eval xs (initial xs args steps cells frames calls) = some r)
    (physical : run c.plan (start xs args steps cells frames calls mem) a = some out) :
    (meter c.plan (start xs args steps cells frames calls mem) a).2 =
      c.plan.body.spent xs (initial xs args steps cells frames calls) := by
  have reserved : 5 ≤ c.plan.slots := by
    have arity := c.arity
    have slots := c.regs.1
    omega
  have room : c.plan.limit ≤ c.plan.pages * 16384 := by
    have h := c.memory.2.2
    rw [Entry.room_eval] at h
    rw [c.limit]
    omega
  let d : Reader := ⟨c.plan,xs,reserved,by rwa [c.limit],by rw [c.limit]; exact c.address,
    c.memory.2.1,room⟩
  have len : xs.length < 2^32 := by have := c.address; omega
  have initialOK : Same d (initial xs args steps cells frames calls)
      (start xs args steps cells frames calls mem) := by
    refine ⟨fun _ _ => rfl,?_,loaded⟩
    simp only [start,initial_env]
    change (BitVec.ofNat 32 xs.length).toNat = xs.length
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt len]
  exact (coupled d a c.plan.first c.plan.body c.safe (Nat.le_refl _) id
    initialOK logical physical).2.2

/-- A prepared pass has the same path cost with or without strict
access checks. Check every word written, including any discarded by
a checkpoint. The final control words are those used by Plan.tally. -/
theorem prepared_meter {e : Entry} (c : Prepared e) (xs args : List Word)
    (steps cells frames calls : Word) (mem : Words)
    (arity : args.length = e.provider.params.length) (size : xs.length ≤ e.limit)
    (loaded : Contains mem 0 xs) :
    let s := initial xs args steps cells frames calls
    let m := start xs args steps cells frames calls mem
    let used := (e.provider.pass [xs] args).1.sink.high
    ∃ out, meter c.plan m = (some out,c.plan.body.spent xs s) ∧
      meter c.plan m (regions c.plan xs.length used) = (some out,c.plan.body.spent xs s) ∧
      out.env c.plan.result = ((c.plan.body.meter xs s).1.getD s).env c.plan.result ∧
      out.env 4 = calls := by
  obtain ⟨r,src,_,_,buffer,width⟩ := c.pass xs args steps cells frames calls arity
  obtain ⟨t,plain,ok,flag,quota,_⟩ := prepared_sound c xs args steps cells frames calls mem
    arity size loaded src width
  have len : ((start xs args steps cells frames calls mem).env 0).toNat = xs.length := by
    simp only [start,initial_env]
    change (BitVec.ofNat 32 xs.length).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := c.address; omega)]
  have guarded := ok.checked
  rw [len] at guarded
  dsimp only
  rw [← buffer,Code.meter_eval,src]
  have costs {a : Access} (runOK : run c.plan (start xs args steps cells frames calls mem) a = some t) :
      meter c.plan (start xs args steps cells frames calls mem) a =
        (some t,c.plan.body.spent xs (initial xs args steps cells frames calls)) :=
    Prod.ext ((meter_run _ _ _).trans runOK)
      (meter_spent c xs args steps cells frames calls mem size loaded src runOK)
  exact ⟨t,costs plain,costs guarded,flag,quota⟩

/- The input test uses two operands, an unsigned comparison and an if.
Each price test keeps one operand below the scalar expression. Each
failed test adds the constant and return of its selected exit. -/
private def inputTest : Cost := ⟨4,2,1⟩
private def wordTest : Cost := ⟨3,1,1⟩
private def ret : Cost := ⟨2,1,1⟩
private def priceTest (e : Cost) : Cost := ⟨3+e.ops,e.stack+1,max 1 e.control⟩

def gateMeter (p : Plan) (w : Env) : Option Bool × Cost :=
  if p.limit < (w 0).toNat then (some false,appendCost inputTest ret)
  else
    let work := appendCost inputTest (priceTest (p.steps.spent w))
    match p.steps.eval w with
    | none => (none,work)
    | some a =>
      if w 1 < a then (some false,appendCost work ret)
      else
        let space := appendCost work (priceTest (p.cells.spent w))
        match p.cells.eval w with
        | none => (none,space)
        | some b =>
          if w 2 < b then (some false,appendCost space ret)
          else
            let depth := appendCost space wordTest
            if w 3 = 0 then (some false,appendCost depth ret)
            else (some true,depth)

theorem gateMeter_gates (p : Plan) (w : Env) : (gateMeter p w).1 = p.gates w := by
  simp only [gateMeter,Plan.gates,BitVec.lt_def,bind]
  split
  · rfl
  cases p.steps.eval w with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    split
    · rfl
    cases p.cells.eval w with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      split
      · rfl
      split
      · rename_i h
        rw [h]
        rfl
      · rename_i h
        have positive : 0 < (w 3).toNat :=
          Nat.pos_of_ne_zero fun z => h (BitVec.toNat_eq.mpr z)
        rw [decide_eq_true positive]
        rfl

/-- Both host replies execute the two arguments, call, if, constant and
return. Work performed by the host is outside the guest instruction bill. -/
private def terminal (flag calls : Word) : Cost :=
  if flag = 0 then appendCost wordTest ret
  else
    let both := appendCost wordTest wordTest
    if calls = 0 then appendCost both ret else appendCost both ⟨6,2,1⟩

private def dispatch (p : Plan) (m : Machine) (host : List Word → Bool) (a : Access) :
    Option Outcome × Cost :=
  let gates := gateMeter p m.env
  match gates.1 with
  | none => (none,gates.2)
  | some false => (some ⟨0,none⟩,gates.2)
  | some true =>
    let pass := meter p m a
    let spent := appendCost gates.2 pass.2
    match pass.1 with
    | none => (none,spent)
    | some out =>
      (some (finish p out host),appendCost spent (terminal (out.env p.result) (out.env 4)))

/-- On success the second component is the cost of the actual path.
Only the first component is meaningful on a trap or decoding failure. -/
def invokeMeter (p : Plan) (bytes : ByteArray) (mem : Words) (n steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (access : Access := {}) : Option Outcome × Cost :=
  match read p bytes with
  | .ok () => dispatch p ⟨Scalar.values ([n,steps,cells,frames,calls] ++ args),mem⟩ host access
  | .error _ => (none,zero)

theorem invokeMeter_invoke (p : Plan) (bytes : ByteArray) (mem : Words)
    (n steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (a : Access := {}) :
    (invokeMeter p bytes mem n steps cells frames calls args host a).1 =
      invoke p bytes mem n steps cells frames calls args host a := by
  rw [invokeMeter,invoke]
  cases read p bytes with
  | error => rfl
  | ok u =>
    cases u
    let m : Machine := ⟨Scalar.values ([n,steps,cells,frames,calls] ++ args),mem⟩
    change (dispatch p m host a).1 = (p.gates m.env).bind _
    simp only [dispatch,gateMeter_gates,meter_run]
    cases p.gates m.env with
    | none => rfl
    | some good =>
      cases good
      · rfl
      · cases run p m a <;> rfl

private theorem work_return (a : Cost) :
    appendCost (appendCost inputTest (priceTest a)) ret = totalCost a zero zero 9 := by
  simp only [appendCost,inputTest,priceTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem space_return (a b : Cost) :
    appendCost (appendCost (appendCost inputTest (priceTest a)) (priceTest b)) ret = totalCost a b zero 12 := by
  simp only [appendCost,inputTest,priceTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem frame_return (a b : Cost) :
    appendCost (appendCost (appendCost (appendCost inputTest (priceTest a)) (priceTest b)) wordTest) ret =
      totalCost a b zero 15 := by
  simp only [appendCost,inputTest,priceTest,wordTest,ret,totalCost,zero]
  congr 1 <;> omega

private theorem pass_return (a b body : Cost) (flag calls : Word) :
    appendCost (appendCost (appendCost (appendCost (appendCost inputTest (priceTest a)) (priceTest b)) wordTest)
      body) (terminal flag calls) =
    totalCost a b body (13 + (if flag = 0 then 5 else if calls = 0 then 8 else 12)) := by
  unfold terminal
  split <;> (try split) <;>
    simp only [appendCost,inputTest,priceTest,wordTest,ret,totalCost] <;>
    congr 1 <;> omega

private def billed (g : Option Bool × Cost) (body : Cost) (flag calls : Word) : Cost :=
  if g.1 = some true then appendCost (appendCost g.2 body) (terminal flag calls) else g.2

private theorem billed_tally (p : Plan) (xs args : List Word) (steps cells frames calls : Word)
    (len : xs.length < 2^32)
    (ok : (gateMeter p (initial xs args steps cells frames calls).env).1 ≠ none) :
    let s := initial xs args steps cells frames calls
    let pass := p.body.meter xs s
    billed (gateMeter p s.env) pass.2 ((pass.1.getD s).env p.result) calls =
      p.tally xs args steps cells frames calls := by
  let s := initial xs args steps cells frames calls
  have n : (s.env 0).toNat = xs.length := by
    simp only [s,initial_env]
    change (BitVec.ofNat 32 xs.length).toNat = xs.length
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt len]
  have w : s.env 1 = steps := by simp only [s,initial_env]; rfl
  have c : s.env 2 = cells := by simp only [s,initial_env]; rfl
  have f : s.env 3 = frames := by simp only [s,initial_env]; rfl
  dsimp only [s] at n w c f
  simp only [Plan.tally,gateMeter,n,w,c,f] at ok ⊢
  by_cases size : p.limit < xs.length
  · rw [ite_eq_left size,ite_eq_left size]
    rfl
  simp only [ite_eq_right size] at ok ⊢
  cases h : p.steps.eval (initial xs args steps cells frames calls).env with
  | none => rw [h] at ok; contradiction
  | some a =>
    simp only [h,Option.getD_some] at ok ⊢
    by_cases work : steps < a
    · simp only [ite_eq_left work]
      exact work_return _
    simp only [ite_eq_right work] at ok ⊢
    cases k : p.cells.eval (initial xs args steps cells frames calls).env with
    | none => rw [k] at ok; contradiction
    | some b =>
      simp only [k,Option.getD_some] at ok ⊢
      by_cases space : cells < b
      · simp only [ite_eq_left space]
        exact space_return _ _
      simp only [ite_eq_right space]
      by_cases depth : frames = 0
      · simp only [ite_eq_left depth]
        exact frame_return _ _
      · simp only [ite_eq_right depth]
        exact pass_return _ _ _ _ _

private theorem dispatch_billed (p : Plan) (m : Machine) (host : List Word → Bool) (a : Access)
    (body : Cost) (flag calls : Word) {permit : Bool}
    (gate : (gateMeter p m.env).1 = some permit)
    (ok : permit = true → ∃ out, meter p m a = (some out,body) ∧
      out.env p.result = flag ∧ out.env 4 = calls) :
    (dispatch p m host a).2 = billed (gateMeter p m.env) body flag calls := by
  cases permit with
  | false =>
    simp only [dispatch,billed,gate]
    rfl
  | true =>
    obtain ⟨out,pass,result,quota⟩ := ok rfl
    simp only [dispatch,billed,gate,pass,result,quota,ite_true]

/-- Physical costs agree with the logical path bill. The memory premise
is conditional because the gate may deny admission without any load. -/
theorem invokeMeter_tally {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (xs args : List Word) (steps cells frames calls : Word)
    (mem : Words) (host : List Word → Bool) (len : xs.length < 2^32)
    (arity : args.length = e.provider.params.length)
    (loaded : e.admitted xs.length (allowance steps cells frames) = true → Contains mem 0 xs) :
    let used := (e.provider.pass [xs] args).1.sink.high
    let observed := fun a =>
      invokeMeter c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args host a
    (observed {}).2 = c.plan.tally xs args steps cells frames calls ∧
    (observed (regions c.plan xs.length used)).2 = c.plan.tally xs args steps cells frames calls := by
  let s := initial xs args steps cells frames calls
  let m := start xs args steps cells frames calls mem
  let pass := c.plan.body.meter xs s
  let permit := e.admitted xs.length (allowance steps cells frames)
  have gate : (gateMeter c.plan m.env).1 = some permit :=
    (gateMeter_gates c.plan s.env).trans (c.gates xs args steps cells frames calls len)
  have price := billed_tally c.plan xs args steps cells frames calls len
    (fun bad => Option.some_ne_none _ (gate.symm.trans bad))
  have paid (a : Access) (ok : permit = true → ∃ out, meter c.plan m a = (some out,pass.2) ∧
      out.env c.plan.result = (pass.1.getD s).env c.plan.result ∧ out.env 4 = calls) :
      (invokeMeter c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args
        host a).2 = c.plan.tally xs args steps cells frames calls := by
    rw [invokeMeter,c.decoded,← initial_env]
    exact (dispatch_billed c.plan m host a _ _ _ gate ok).trans price
  have admitted (yes : permit = true) := prepared_meter c.toPrepared xs args steps cells frames
    calls mem arity ((e.admitted_iff _ _).mp yes).1 (loaded yes)
  constructor
  · apply paid
    intro yes
    obtain ⟨out,run,_,flag,quota⟩ := admitted yes
    exact ⟨out,run,flag,quota⟩
  · apply paid
    intro yes
    obtain ⟨out,_,run,flag,quota⟩ := admitted yes
    exact ⟨out,run,flag,quota⟩

end Lorenz.Plugin.Memory

namespace Lorenz.Plugin.Certificate
open Wasm (Word)

/-- The checked guest returns the source outcome and incurs the same
instruction, value stack and control label costs under both access policies.
The public bill bounds all three measurements. -/
theorem deployed_meter {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (xs args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32) (arity : args.length = e.provider.params.length)
    (loaded : e.admitted xs.length (allowance steps cells frames) = true → Memory.Contains mem 0 xs) :
    let used := (e.provider.pass [xs] args).1.sink.high
    let cost := c.plan.tally xs args steps cells frames calls
    let expected := (some (e.run xs args (allowance steps cells frames) calls.toNat host),cost)
    let measured := fun a =>
      Memory.invokeMeter c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args host a
    measured {} = expected ∧ measured (Memory.regions c.plan xs.length used) = expected ∧
      cost.Le c.bill.toCost := by
  obtain ⟨plain,checked⟩ := c.deployed xs args steps cells frames calls mem host len arity loaded
  obtain ⟨raw,watched⟩ :=
    Memory.invokeMeter_tally c xs args steps cells frames calls mem host len arity loaded
  have bound := (c.checked xs args steps cells frames calls host len arity).2
  refine ⟨Prod.ext ?_ raw,Prod.ext ?_ watched,bound⟩
  · exact (Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ _).trans plain
  · exact (Memory.invokeMeter_invoke _ _ _ _ _ _ _ _ _ _ _).trans checked

end Lorenz.Plugin.Certificate
