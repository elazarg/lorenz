import Lorenz.Plugin.Machine
import Lorenz.Plugin.Prepare

/-!
# One simulation for results, access masks and the instruction meter

Given a successful logical pass, the physical machine follows the same
path for every access mask that admits the initialized reader and scratch prefixes.
The induction maintains the word values and the price of the path together.
-/
namespace Lorenz.Plugin.Memory
open Wasm (Word Env Cost)

/-- The scratch output is ordered as the host will read it. Only the
logical pass stores this list in reverse order. -/
structure Agrees (p : Plan) (before : Machine) (s : State) (m : Machine) : Prop where
  locals : ∀ i, i < p.slots → m.env i = s.env i
  header : ∀ i, i < 4 + p.readers → m.env i = before.env i
  count : (m.env p.slots).toNat = s.sink.size
  mark : p.body.needsMark = true → (m.env (p.slots+1)).toNat = s.sink.mark
  scratch : Contains m.mem p.scratch s.output.reverse
  stop : m.stopped = s.stopped
  untouched : ∀ i, i < p.scratch ∨ p.scratch + s.sink.high ≤ i → m.mem i = before.mem i

variable {p : Plan} {before m t u : Machine} {s : State}

/-- The input prefix ends before scratch even for the final reader. -/
private theorem reader_end {rs : Stream.Readers} (size : span (sizes rs) ≤ p.limit)
    {reader : Nat} (valid : reader < p.readers) :
    p.base reader + (Stream.readAt rs reader).length ≤ p.scratch := by
  have lt := Nat.le_trans (Stream.length_readAt rs reader _ (bounded rs)) size
  apply Nat.le_trans (Nat.add_le_add_left lt _)
  exact p.reader_end valid

theorem Agrees.input {rs : Stream.Readers} (ok : Agrees p before s m)
    (loaded : Staged p before.mem rs) (size : span (sizes rs) ≤ p.limit) :
    Staged p m.mem rs := by
  intro reader valid i v hv
  have lt := (List.getElem?_eq_some_iff.mp hv).choose
  have bound := reader_end size valid
  exact (ok.untouched _ (.inl (by omega))).trans (loaded reader valid _ _ hv)

theorem Agrees.result (ok : Agrees p before s m) (valid : p.result < p.slots) :
    m.env p.result = s.env p.result := ok.locals _ valid

/-- Resolve the pointer and count supplied to the host. The pointer must
fit even when the payload is empty and no store has run. -/
theorem Agrees.payload (ok : Agrees p before s m) (size : p.scratch < 2^30) :
    slice m.mem ((BitVec.ofNat 32 (4 * p.scratch)).toNat / 4) (m.env p.slots).toNat =
      s.output.reverse := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mul_div_cancel_left _ (by decide),
    ok.count]
  simpa only [State.output,List.length_reverse,s.sink.length_eq] using ok.scratch.slice_eq

theorem eval_eq {slots : Nat} {e : Wasm.Expr} (safe : readsBelow slots e = true)
    {w w' : Env} (same : ∀ i, i < slots → w i = w' i) : e.eval w = e.eval w' := by
  induction e with
  | const => rfl
  | get i =>
    exact congrArg some (same i (of_decide_eq_true safe))
  | eqz x hx => rw [Wasm.Expr.eval,Wasm.Expr.eval,hx safe]
  | bin _ _ _ hx hy =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    rw [Wasm.Expr.eval,Wasm.Expr.eval,hx left,hy right]
  | select _ _ _ hx hy hz | branch _ _ _ hx hy hz =>
    obtain ⟨both,c⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    rw [Wasm.Expr.eval,Wasm.Expr.eval,hx a,hy b,hz c]

private theorem extend {mem : Words} {xs : List Word} {base : Nat}
    (ok : Contains mem base xs) (x : Word) :
    Contains (Wasm.store mem (base + xs.length) x) base (xs ++ [x]) := by
  intro i v hit
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt] at hit
    rw [Wasm.store,ite_eq_right (by omega)]
    exact ok i v hit
  · have fit := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [List.length_append,List.length_cons,List.length_nil] at fit
    obtain rfl : i = xs.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,List.getElem?_cons_zero] at hit
    cases hit
    simp [Wasm.store]

private theorem Agrees.set (ok : Agrees p before s m) {i : Nat}
    (valid : 4 + p.readers ≤ i ∧ i < p.slots) (v : Word) :
    Agrees p before (s.write i v) (m.set i v) where
  locals j hj := by simp [Machine.set,Wasm.store,ok.locals j hj]
  header j hj := by
    simp [Machine.set,Wasm.store,show j ≠ i by omega,ok.header j hj]
  count := by
    simpa [Machine.set,Wasm.store,show p.slots ≠ i by omega,State.write] using ok.count
  mark yes := by
    simpa [Machine.set,Wasm.store,show p.slots + 1 ≠ i by omega,State.write] using ok.mark yes
  scratch := ok.scratch
  stop := ok.stop
  untouched := ok.untouched

private theorem Agrees.signal (ok : Agrees p before s m) (flag : Bool) :
    Agrees p before {s with stopped := flag} {m with stopped := flag} :=
  ⟨ok.locals,ok.header,ok.count,ok.mark,ok.scratch,rfl,ok.untouched⟩

private theorem Agrees.cursor (ok : Agrees p before s m) {cur : Nat}
    (reserved : 4 + p.readers ≤ p.slots) (high : p.first ≤ cur) (v : Word) :
    Agrees p before s (m.set cur v) := by
  have large := Nat.lt_of_lt_of_le (count_lt_first p) high
  refine ⟨?_,?_,?_,?_,ok.scratch,ok.stop,ok.untouched⟩
  · intro j hj
    simp [Machine.set,Wasm.store,show j ≠ cur by omega,ok.locals j hj]
  · intro j hj
    simp [Machine.set,Wasm.store,show j ≠ cur by omega,ok.header j hj]
  · simp [Machine.set,Wasm.store,Nat.ne_of_lt large,ok.count]
  · intro yes
    have lt := Nat.lt_of_lt_of_le (mark_lt_first yes) high
    simp [Machine.set,Wasm.store,Nat.ne_of_lt lt,ok.mark yes]

private def push (m : Machine) (p : Plan) (count : Nat) (v : Word) : Machine :=
  { m with mem := Wasm.store m.mem (p.scratch + count) v }.inc p.slots

private theorem Agrees.emit (ok : Agrees p before s m) (reserved : 4 + p.readers ≤ p.slots)
    (small : s.sink.size < 2^30) (v : Word) :
    Agrees p before {s with sink := s.sink.push v} (push m p s.sink.size v) where
  locals j hj := by simp [push,Machine.inc,Machine.set,Wasm.store,Nat.ne_of_lt hj,ok.locals j hj]
  header j hj := by
    simp [push,Machine.inc,Machine.set,Wasm.store,show j ≠ p.slots by omega,ok.header j hj]
  count := by
    have first := increment_exact (i := m.env p.slots) (by rwa [ok.count])
    simp only [push,Machine.inc,Machine.set,Wasm.store,ite_true,first,ok.count,Stream.Sink.push]
  mark yes := by
    simp [push,Machine.inc,Machine.set,Wasm.store,Stream.Sink.push,ok.mark yes]
  scratch := by
    simpa only [push,Machine.inc,Machine.set,State.output,Stream.Sink.push,List.length_reverse,
      s.sink.length_eq,List.reverse_cons] using extend ok.scratch v
  stop := ok.stop
  untouched j hj := by
    change j < p.scratch ∨ p.scratch + max s.sink.high (s.sink.size+1) ≤ j at hj
    change Wasm.store m.mem (p.scratch + s.sink.size) v j = _
    rw [Wasm.store,ite_eq_right (by omega),ok.untouched _ (by omega)]

private theorem Agrees.settle (ok : Agrees p before s m)
    (reserved : 4 + p.readers ≤ p.slots) (enabled : p.body.needsMark = true) (v : Word) :
    Agrees p before {s with sink := s.sink.finish v} (m.settle p v) where
  locals j hj := by
    rw [Machine.settle_env _ _ _ (by omega) (by omega),ok.locals j hj]
    rfl
  header j hj := by rw [Machine.settle_env _ _ _ (by omega) (by omega),ok.header j hj]
  count := by
    change _ = (s.sink.finish v).size
    rw [Stream.Sink.finish_size,Machine.settle]
    split
    · simp [Machine.set,Wasm.store,ok.mark enabled]
    · simp [Machine.set,Wasm.store,ok.count]
  mark yes := by
    change _ = (s.sink.finish v).mark
    rw [Stream.Sink.finish_mark,Stream.Sink.finish_size,Machine.settle]
    split
    · simp [Machine.set,Wasm.store,ok.mark yes]
    · simp [Machine.set,Wasm.store,ok.count]
  scratch := by
    rw [Machine.settle_mem]
    exact ok.scratch.prefix (s.sink.finish_prefix v)
  stop := by unfold Machine.settle; split <;> exact ok.stop
  untouched i hi := by
    rw [Machine.settle_mem]
    apply ok.untouched
    simpa only [Stream.Sink.finish_high] using hi

/-- The same input and final width apply inside every loop and branch. -/
private structure Setup where
  p : Plan
  rs : Stream.Readers
  before : Machine
  width : Nat
  reserved : 4 + p.readers ≤ p.slots
  size : span (sizes rs) ≤ p.limit
  address : p.scratch < 2^30
  pages : p.pages ≤ 65536
  room : p.scratch + width ≤ p.pages * 16384
  loaded : Staged p before.mem rs
  length : ∀ reader, reader < p.readers →
    (before.env (lenSlot reader)).toNat = (Stream.readAt rs reader).length

private def Allowed (d : Setup) (a : Access) : Prop :=
  a.Covers d.p (sizes d.rs) d.width

variable {d : Setup} {cur : Nat}

/-- Ancestor cursors remain live while the current scan runs. No store
to a local may affect a register beyond the declared frame either. -/
private def Keeps (p : Plan) (cur : Nat) (m t : Machine) : Prop :=
  ∀ j, p.first ≤ j → j < cur ∨ p.locals ≤ j → t.env j = m.env j

private theorem Keeps.refl (m : Machine) : Keeps p cur m m := fun _ _ _ => rfl

private theorem Keeps.trans (h : Keeps p cur m t) (g : Keeps p cur t u) :
    Keeps p cur m u := fun j hi out => (g j hi out).trans (h j hi out)

private theorem Keeps.down (h : Keeps p (cur+1) m t) : Keeps p cur m t :=
  fun j hi out => h j hi (by omega)

private theorem Keeps.set (m : Machine) (i : Nat) (v : Word)
    (valid : i ≤ p.slots ∨ cur ≤ i ∧ i < p.locals) : Keeps p cur m (m.set i v) := by
  intro j hi out
  have := count_lt_first p
  simp [Machine.set,Wasm.store,show j ≠ i by omega]

private theorem Agrees.afterGates (ok : Agrees p before s m) (reserved : 4 + p.readers ≤ p.slots) :
    Agrees p before s (m.afterGates p) ∧ Keeps p p.first m (m.afterGates p) := by
  unfold Machine.afterGates Plan.gateEnv
  split
  · exact ⟨ok,Keeps.refl _⟩
  · rename_i many
    have top : p.first ≤ p.top ∧ p.top < p.locals := by
      simp [Plan.top,Plan.locals,many]
    exact ⟨ok.cursor reserved top.1 _, Keeps.set m p.top _ (.inr top)⟩

private theorem length_eq (ok : Agrees d.p d.before s m)
    {reader : Nat} (valid : reader < d.p.readers) :
    (m.env (lenSlot reader)).toNat = (Stream.readAt d.rs reader).length := by
  have header : lenSlot reader < 4 + d.p.readers := by
    cases reader <;> simp only [lenSlot] <;> omega
  rw [ok.header _ header,d.length _ valid]

private theorem load_eq (ok : Agrees d.p d.before s m) {a : Access} (watch : Allowed d a)
    {reader : Nat} (valid : reader < d.p.readers)
    {v : Word} (hit : (Stream.readAt d.rs reader)[(m.env cur).toNat]? = some v) :
    m.load d.p a reader cur = some v := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have bound := reader_end d.size valid
  have room := d.room
  have loc := (address_exact (base := d.p.base reader) (i := m.env cur) d.pages (by omega)).word
  have val := ok.input d.loaded d.size reader valid _ _ hit
  have size : (sizes d.rs)[reader]?.getD 0 = (Stream.readAt d.rs reader).length := by
    simp only [sizes,Stream.readAt,List.getElem?_map]
    cases d.rs[reader]? <;> rfl
  have allow := watch.1 reader valid (m.env cur).toNat (by rwa [size])
  simp [Machine.load,loc,allow,val]

private theorem emit_eq (ok : Agrees d.p d.before s m) {a : Access} (watch : Allowed d a)
    (fits : s.sink.size < d.width) (v : Word) :
    m.emit d.p a v = some (push m d.p s.sink.size v) := by
  have bound : d.p.scratch + (m.env d.p.slots).toNat < d.p.pages * 16384 := by
    rw [ok.count]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left fits _) d.room
  have loc := (address_exact d.pages bound).word
  rw [ok.count] at loc
  simp [Machine.emit,loc,watch.2 _ fits,push]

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
  simp only [test,visit,throughBody,appendCost]
  congr 1 <;> omega

private theorem store_cost (c : Cost) :
    storeCost c = ⟨c.ops + 8,max 2 (1+c.stack),c.control⟩ := by
  simp only [storeCost,appendCost]
  congr 1 <;> omega

private theorem body_cost (c b : Cost) :
    throughBody c b = appendCost (test c) ⟨5+b.ops,b.stack,b.control+2⟩ := by
  simp only [test,throughBody,appendCost]
  congr 1 <;> omega

/-- One witness covers the words, branch outcome, price and safety of
the same path. In particular, two different paths of equal cost cannot
be used to justify the result and the bill separately. -/
private def Sim (d : Setup) (cur : Nat) (source : State → Option State × Cost)
    (target : Access → Machine → Option Machine × Cost)
    (ready : Machine → Prop := fun _ => True) : Prop :=
  ∀ {s r fee}, source s = (some r,fee) → s.sink.high ≤ r.sink.high ∧
    ∀ {m}, Agrees d.p d.before s m → ready m → r.sink.high ≤ d.width →
      ∃ t, Agrees d.p d.before r t ∧ Keeps d.p cur m t ∧
        ∀ a, Allowed d a → target a m = (some t,fee)

private def Position (d : Setup) (reader cur : Nat) (rest : List Word) (m : Machine) : Prop :=
  (m.env cur).toNat + rest.length = (Stream.readAt d.rs reader).length ∧
    (Stream.readAt d.rs reader).drop (m.env cur).toNat = rest

private theorem visits_sound {reader i : Nat} {b : Code}
    (high : d.p.first ≤ cur) (inside : cur < d.p.locals) (valid : reader < d.p.readers)
    (binding : 4 + d.p.readers ≤ i ∧ i < d.p.slots)
    (body : Sim d (cur+1) (b.meter d.rs) (fun a => executeMeter d.p a b (cur+1)))
    (rest : List Word) (acc : Cost) :
    Sim d cur (fun s => meterVisits i (b.meter d.rs) rest s (test acc))
      (fun a m => loopMeter d.p a reader cur i (executeMeter d.p a b (cur+1)) rest.length m acc)
      (Position d reader cur rest) := by
  induction rest generalizing acc with
  | nil =>
    intro s r fee run
    cases run
    refine ⟨Nat.le_refl _,?_⟩
    intro m known pos _
    refine ⟨m,known,Keeps.refl _,?_⟩
    intro a _
    have done : (m.env cur).toNat ≥ (m.env (lenSlot reader)).toNat := by
      rw [length_eq known valid]
      exact Nat.le_of_eq pos.1.symm
    simp only [List.length_nil,loopMeter,ite_eq_left done]
  | cons v vs ih =>
    intro s r fee run
    dsimp only at run
    rw [meterVisits] at run
    generalize step : b.meter d.rs (s.write i v) = pair
    obtain ⟨result,spent⟩ := pair
    cases result with
    | none => simp [step] at run
    | some u =>
      obtain ⟨first,executeBody⟩ := body step
      have start {m : Machine} (known : Agrees d.p d.before s m)
          (pos : Position d reader cur (v::vs) m) (fit : u.sink.high ≤ d.width) :
          ∃ w, Agrees d.p d.before u w ∧ Keeps d.p (cur+1) (m.set i v) w ∧
            Keeps d.p cur m w ∧ ∀ a, Allowed d a →
              loopMeter d.p a reader cur i (executeMeter d.p a b (cur+1)) (v::vs).length m acc =
                if u.stopped then (some {w with stopped := false},throughBody acc spent)
                else loopMeter d.p a reader cur i (executeMeter d.p a b (cur+1))
                  vs.length (w.inc cur) (visit acc spent) := by
        obtain ⟨n,remaining⟩ := pos
        rw [List.length_cons] at n
        have hit : (Stream.readAt d.rs reader)[(m.env cur).toNat]? = some v := by
          rw [← List.head?_drop,remaining]
          rfl
        obtain ⟨w,hw,keep,visitBody⟩ := executeBody (known.set binding v) trivial fit
        have init : Keeps d.p cur m (m.set i v) := Keeps.set _ _ _ (.inl (Nat.le_of_lt binding.2))
        refine ⟨w,hw,keep,init.trans keep.down,?_⟩
        intro a watch
        have go : ¬(m.env cur).toNat ≥ (m.env (lenSlot reader)).toNat := by
          rw [length_eq known valid]
          omega
        simp only [List.length_cons,loopMeter,ite_eq_right go,load_eq known watch valid hit,
          visitBody a watch,hw.stop]
      cases halted : u.stopped with
      | true =>
        simp only [step,halted,ite_true,Prod.mk.injEq,Option.some.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        refine ⟨first,?_⟩
        intro m known pos fit
        obtain ⟨w,hw,_,keep,finish⟩ := start known pos fit
        refine ⟨_,hw.signal false,keep,?_⟩
        intro a watch
        dsimp only
        rw [finish a watch,ite_eq_left halted,body_cost]
      | false =>
        simp only [step,halted,Bool.false_eq_true,ite_false,← test_visit] at run
        obtain ⟨tail,executeRest⟩ := ih (visit acc spent) run
        refine ⟨Nat.le_trans first tail,?_⟩
        intro m known pos fit
        obtain ⟨w,hw,keep,prior,visitBody⟩ := start known pos (Nat.le_trans tail fit)
        obtain ⟨n,remaining⟩ := pos
        rw [List.length_cons] at n
        have same : w.env cur = m.env cur := by
          rw [keep cur high (.inl (Nat.lt_succ_self _))]
          have := count_lt_first d.p
          simp [Machine.set,Wasm.store,show cur ≠ i by omega]
        have next : ((w.inc cur).env cur).toNat = (m.env cur).toNat + 1 := by
          have bound := reader_end d.size valid
          have small := d.address
          simp only [Machine.inc,Machine.set,Wasm.store,ite_true,same]
          exact increment_exact (by omega)
        have pos' : Position d reader cur vs (w.inc cur) := by
          unfold Position
          rw [next,← List.tail_drop,remaining,List.tail_cons]
          exact ⟨by omega,rfl⟩
        have advanced : Agrees d.p d.before u (w.inc cur) := hw.cursor d.reserved high _
        obtain ⟨last,result,preserved,finish⟩ := executeRest advanced pos' fit
        have inc : Keeps d.p cur w (w.inc cur) := Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,inside⟩)
        refine ⟨last,result,(prior.trans inc).trans preserved,?_⟩
        intro a watch
        simpa only [visitBody a watch,halted,Bool.false_eq_true,ite_false] using finish a watch

/-- The tee writes the temporary on both paths. A miss does no load, even
for an index whose byte shift would wrap. Both arms can reuse the temporary. -/
private theorem probe_sound {reader i : Nat} {e : Wasm.Expr} {y n : Code}
    (high : d.p.first ≤ cur) (inside : cur < d.p.locals) (valid : reader < d.p.readers)
    (binding : 4 + d.p.readers ≤ i ∧ i < d.p.slots) (read : readsBelow d.p.slots e = true)
    (yes : Sim d cur (y.meter d.rs) (fun a => executeMeter d.p a y cur))
    (no : Sim d cur (n.meter d.rs) (fun a => executeMeter d.p a n cur)) :
    Sim d cur ((Code.probe reader i e y n).meter d.rs)
      (fun a => executeMeter d.p a (.probe reader i e y n) cur) := by
  intro s r fee run
  rw [Code.meter,Code.meterWith,← Code.meter] at run
  cases value : e.eval s.env with
  | none => simp [value] at run
  | some k =>
    have saved (m : Machine) : Keeps d.p cur m (m.set cur k) :=
      Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,inside⟩)
    cases lookup : (Stream.readAt d.rs reader)[k.toNat]? with
    | none =>
      have miss := Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp lookup)
      simp only [value,lookup,Prod.mk.injEq] at run
      obtain ⟨done,rfl⟩ := run
      obtain ⟨size,exec⟩ := no (s := s) (r := r) (fee := (n.meter d.rs s).2) (Prod.ext done rfl)
      refine ⟨size,?_⟩
      intro m known _ fits
      have tee := known.cursor d.reserved high k
      obtain ⟨t,ok,kept,finish⟩ := exec tee trivial fits
      refine ⟨t,ok,(saved m).trans kept,?_⟩
      intro a watch
      simp only [executeMeter,eval_eq read known.locals,value,spent_eq read known.locals,
        length_eq tee valid,ite_eq_right miss,finish a watch]
    | some v =>
      have hit := (List.getElem?_eq_some_iff.mp lookup).choose
      simp only [value,lookup,Prod.mk.injEq] at run
      obtain ⟨done,rfl⟩ := run
      obtain ⟨size,exec⟩ := yes (s := s.write i v) (r := r)
        (fee := (y.meter d.rs (s.write i v)).2) (Prod.ext done rfl)
      refine ⟨size,?_⟩
      intro m known _ fits
      have tee := known.cursor d.reserved high k
      obtain ⟨t,ok,kept,finish⟩ := exec (tee.set binding v) trivial fits
      have write : Keeps d.p cur (m.set cur k) ((m.set cur k).set i v) :=
        Keeps.set _ _ _ (.inl (Nat.le_of_lt binding.2))
      refine ⟨t,ok,(saved m).trans (write.trans kept),?_⟩
      intro a watch
      have load : (m.set cur k).load d.p a reader cur = some v :=
        load_eq tee watch valid (by simpa [Machine.set,Wasm.store] using lookup)
      simp only [executeMeter,eval_eq read known.locals,value,spent_eq read known.locals,
        length_eq tee valid,ite_eq_left hit,load,finish a watch]

private theorem simulate (d : Setup) (b : Code) (cur : Nat) (safe : b.scoped d.p.readers d.p.slots = true)
    (marks : b.needsMark = true → d.p.body.needsMark = true)
    (high : d.p.first ≤ cur) (space : cur + b.temps ≤ d.p.locals) :
    Sim d cur (b.meter d.rs) (fun a => executeMeter d.p a b cur) := by
  induction b generalizing cur with
  | skip =>
    intro s r fee run
    cases run
    exact ⟨Nat.le_refl _,fun {_} h _ _ => ⟨_,h,Keeps.refl _,fun _ _ => rfl⟩⟩
  | stop =>
    intro s r fee run
    cases run
    refine ⟨Nat.le_refl _,?_⟩
    intro m known _ _
    exact ⟨_,known.signal true,Keeps.refl _,fun _ _ => rfl⟩
  | set i e =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    intro s r fee run
    simp only [Code.meter,Code.meterWith,Code.eval,Prod.mk.injEq] at run
    obtain ⟨one,rfl⟩ := run
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp one
    refine ⟨Nat.le_refl _,?_⟩
    intro m known _ _
    refine ⟨m.set i v,known.set safe.1 v,Keeps.set _ _ _ (.inl (Nat.le_of_lt safe.1.2)),?_⟩
    intro a _
    simp [executeMeter,execute,eval_eq safe.2 known.locals,spent_eq safe.2 known.locals,value]
  | emit e =>
    intro s r fee run
    simp only [Code.meter,Code.meterWith,Code.eval,Prod.mk.injEq] at run
    obtain ⟨one,rfl⟩ := run
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp one
    refine ⟨Nat.le_max_left ..,?_⟩
    intro m known _ fits
    have room : s.sink.size < d.width := Nat.le_trans (Nat.le_max_right ..) fits
    have small : s.sink.size < 2^30 := by
      have := d.pages
      have := d.room
      omega
    refine ⟨push m d.p s.sink.size v,known.emit d.reserved small v,?_,?_⟩
    · intro j hj _
      have := count_lt_first d.p
      simp [push,Machine.inc,Machine.set,Wasm.store,show j ≠ d.p.slots by omega]
    · intro a watch
      have read : readsBelow d.p.slots e = true := safe
      simp [executeMeter,execute,eval_eq read known.locals,spent_eq read known.locals,
        value,emit_eq known watch room,store_cost]
      rfl
  | finish e =>
    intro s r fee run
    simp only [Code.meter,Code.meterWith,Code.eval,Prod.mk.injEq] at run
    obtain ⟨one,rfl⟩ := run
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp one
    have enabled := marks rfl
    refine ⟨Nat.le_of_eq (s.sink.finish_high v).symm,?_⟩
    intro m known _ _
    refine ⟨m.settle d.p v,known.settle d.reserved enabled v,?_,?_⟩
    · intro j hj _
      have := mark_lt_first enabled
      exact Machine.settle_env _ _ _ (by omega) (by omega)
    · intro a _
      have read : readsBelow d.p.slots e = true := safe
      simp [executeMeter,execute,eval_eq read known.locals,spent_eq read known.locals,value]
  | seq x y hx hy =>
    rw [Code.temps] at space
    rw [Code.needsMark,Bool.or_eq_true] at marks
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    intro s r fee run
    rw [Code.meter,Code.meterWith,← Code.meter] at run
    generalize one : x.meter d.rs s = pair at run
    rcases pair with ⟨(_ | u),c⟩
    · simp at run
    obtain ⟨first,executeX⟩ := hx cur left (fun yes => marks (.inl yes)) high (by omega) one
    cases halt : u.stopped with
    | true =>
      simp only [halt,ite_true,Prod.mk.injEq,Option.some.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨first,?_⟩
      intro m known _ fits
      obtain ⟨t,ht,ct,executeT⟩ := executeX known trivial fits
      exact ⟨t,ht,ct,by intro a h; simp [executeMeter,chain,executeT a h,ht.stop,halt]⟩
    | false =>
      simp only [halt,Bool.false_eq_true,ite_false,Prod.mk.injEq] at run
      obtain ⟨two,rfl⟩ := run
      obtain ⟨last,executeY⟩ := hy cur right (fun yes => marks (.inr yes)) high (by omega)
        (r := r) (s := u) (fee := (y.meter d.rs u).2) (Prod.ext two rfl)
      refine ⟨Nat.le_trans first last,?_⟩
      intro m known _ fits
      obtain ⟨t,ht,ct,executeT⟩ := executeX known trivial (Nat.le_trans last fits)
      obtain ⟨w,hw,cw,executeW⟩ := executeY ht trivial fits
      refine ⟨w,hw,ct.trans cw,?_⟩
      intro a watch
      simp [executeMeter,chain,executeT a watch,ht.stop,halt,executeW a watch]
  | branch e x y hx hy =>
    rw [Code.temps] at space
    rw [Code.needsMark,Bool.or_eq_true] at marks
    simp only [Code.scoped,Bool.and_eq_true] at safe
    obtain ⟨⟨read,left⟩,right⟩ := safe
    intro s r fee run
    rw [Code.meter,Code.meterWith,← Code.meter] at run
    cases value : e.eval s.env with
    | none => simp [value] at run
    | some v =>
      have selected : Sim d cur (fun s => if v = 0 then y.meter d.rs s else x.meter d.rs s)
          (fun a m => if v = 0 then executeMeter d.p a y cur m else executeMeter d.p a x cur m) := by
        by_cases z : v = 0
        · simp only [ite_eq_left z]
          exact hy cur right (fun yes => marks (.inr yes)) high (by omega)
        · simp only [ite_eq_right z]
          exact hx cur left (fun yes => marks (.inl yes)) high (by omega)
      simp only [value,Prod.mk.injEq] at run
      obtain ⟨hit,rfl⟩ := run
      have paired := selected (s := s) (r := r)
        (fee := (if v = 0 then y.meter d.rs s else x.meter d.rs s).2) (Prod.ext hit rfl)
      refine ⟨paired.1,?_⟩
      intro m known _ fits
      obtain ⟨t,ht,ct,finish⟩ := paired.2 known trivial fits
      refine ⟨t,ht,ct,?_⟩
      intro a watch
      have taken := finish a watch
      dsimp only at taken
      simp only [executeMeter,eval_eq read known.locals,value,spent_eq read known.locals,taken]
  | probe reader i e y n hy hn =>
    rw [Code.temps] at space
    rw [Code.needsMark,Bool.or_eq_true] at marks
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    obtain ⟨⟨⟨⟨valid,binding⟩,read⟩,left⟩,right⟩ := safe
    exact probe_sound high (by omega) valid binding read
      (hy cur left (fun yes => marks (.inl yes)) high (by omega))
      (hn cur right (fun yes => marks (.inr yes)) high (by omega))
  | scan reader i b ih =>
    rw [Code.temps] at space
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    have inside : cur < d.p.locals := by omega
    intro s r fee run
    obtain ⟨size,scan⟩ := visits_sound (b := b) high inside safe.1.1 safe.1.2
      (ih (cur+1) safe.2 marks (by omega) (by omega)) (Stream.readAt d.rs reader) startScan run
    refine ⟨size,?_⟩
    intro m known _ fits
    have pos : Position d reader cur (Stream.readAt d.rs reader) (m.set cur 0) := by
      simp [Position,Machine.set,Wasm.store]
    obtain ⟨t,ht,ct,finish⟩ := scan (known.cursor d.reserved high 0) pos fits
    have init : Keeps d.p cur m (m.set cur 0) := Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,inside⟩)
    refine ⟨t,ht,init.trans ct,?_⟩
    intro a watch
    simpa only [executeMeter,length_eq known safe.1.1] using finish a watch

private theorem initial_agrees (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) (positive : 0 < p.readers)
    (count : rs.length = p.readers) (arity : 4 + p.readers + args.length ≤ p.slots) :
    let m := start rs args steps cells frames calls mem
    Agrees p m (initial rs args steps cells frames calls) m := by
  let values := arguments (sizes rs) args steps cells frames calls
  have empty (i : Nat) (h : p.slots ≤ i) :
      ((start rs args steps cells frames calls mem).env i).toNat = 0 := by
    have length : values.length ≤ i := by simp [values,arguments,count]; omega
    simp only [start,initial_env]
    change (values[i]?.getD (0 : Word)).toNat = 0
    rw [List.getElem?_eq_none length]
    rfl
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,empty _ (Nat.le_refl _),
    fun _ => empty _ (Nat.le_succ _),?_,rfl,fun _ _ => rfl⟩
  intro i v hit
  cases hit

/-- The ordinary execution agrees with an execution that traps on
a load from padding or a store outside the used scratch prefix. -/
structure Result (p : Plan) (before : Machine) (ns : List Nat) (r : State) (out : Machine)
    (fee : Cost) : Prop
    extends Agrees p before r out where
  charged : ∀ a, a.Covers p ns r.sink.high →
    meter p before a = (some out,fee)
  outside : ∀ i, p.locals ≤ i → out.env i = before.env i

theorem Result.measured {ns : List Nat} {r : State} {out : Machine} {fee : Cost}
    (h : Result p before ns r out fee) : meter p before = (some out,fee) :=
  h.charged {} ⟨fun _ _ _ _ => rfl,fun _ _ => rfl⟩

theorem Result.watched {ns : List Nat} {r : State} {out : Machine} {fee : Cost}
    (h : Result p before ns r out fee) :
    meter p before (regions p ns r.sink.high) = (some out,fee) :=
  h.charged _ (regions_cover ..)

theorem Result.checked {ns : List Nat} {r : State} {out : Machine} {fee : Cost}
    (h : Result p before ns r out fee) :
    run p before (regions p ns r.sink.high) = some out :=
  (meter_run p before (regions p ns r.sink.high)).symm.trans
    (congrArg Prod.fst h.watched)

/-- A successful logical pass with enough room runs on every memory
containing the initialized input. User locals, budgets, scratch contents
and the count and optional mark are recovered from the same machine. -/
theorem run_sound (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (safe : p.body.scoped p.readers p.slots = true) (positive : 0 < p.readers)
    (len : span (sizes rs) < 2^32) (count : rs.length = p.readers)
    (arity : 4 + p.readers + args.length ≤ p.slots) (size : span (sizes rs) ≤ p.limit)
    (address : p.scratch < 2^30) (pages : p.pages ≤ 65536) (loaded : Staged p mem rs)
    (logical : p.body.eval rs (initial rs args steps cells frames calls) = some r)
    (room : p.scratch + r.sink.high ≤ p.pages * 16384) :
    let before := start rs args steps cells frames calls mem
    ∃ out, run p before = some out ∧ Result p before (sizes rs) r out
      (p.body.spent rs (initial rs args steps cells frames calls)) := by
  let before := start rs args steps cells frames calls mem
  let d : Setup := ⟨p,rs,before,r.sink.high,by omega,size,address,pages,room,loaded,
    fun reader valid => length_at rs args steps cells frames calls reader (by rwa [count]) len⟩
  have billed : p.body.meter rs (initial rs args steps cells frames calls) =
      (some r,p.body.spent rs (initial rs args steps cells frames calls)) :=
    Prod.ext ((Code.meter_eval ..).trans logical) rfl
  obtain ⟨_,exec⟩ := simulate d p.body p.first safe id (Nat.le_refl _) (Nat.le_add_right ..) billed
  have init := initial_agrees p rs args steps cells frames calls mem positive count arity
  obtain ⟨ready,pre⟩ := init.afterGates (by omega)
  obtain ⟨out,done,kept,pass⟩ := exec ready trivial (Nat.le_refl _)
  have plain := pass {} ⟨fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨out,(meter_run ..).symm.trans (congrArg Prod.fst plain),done,pass,?_⟩
  intro i hi
  have lower : p.first ≤ i := by unfold Plan.locals at hi; omega
  exact (pre.trans kept) i lower (.inr hi)

/-- Discharge the layout obligations using preparation and a logical
pass bound. These three readbacks feed the terminal decision and call. -/
theorem placed_sound {e : Entry} (c : Prepared e)
    (place : Placement) (pages : Nat)
    (address : (c.plan.atSite place pages).scratch < 2^30)
    (space : pages ≤ 65536 ∧ (c.plan.atSite place pages).scratch + e.provider.width e.limit ≤ pages * 16384)
    (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (funded : span (sizes rs) ≤ e.limit)
    (loaded : Staged (c.plan.atSite place pages) mem rs)
    (logical : c.plan.body.eval rs (initial rs args steps cells frames calls) = some r)
    (width : r.sink.high ≤ e.provider.width (span (sizes rs))) :
    let before := start rs args steps cells frames calls mem
    ∃ out, run (c.plan.atSite place pages) before = some out ∧ Result (c.plan.atSite place pages) before (sizes rs) r out
      (c.plan.body.spent rs (initial rs args steps cells frames calls)) ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      slice out.mem ((BitVec.ofNat 32 (4 * (c.plan.atSite place pages).scratch)).toNat / 4) (out.env c.plan.slots).toNat =
        r.output.reverse := by
  have positive : 0 < c.plan.readers := by rw [c.readers]; exact e.positive
  have params : 4 + c.plan.readers + args.length ≤ c.plan.slots := by
    rw [c.readers,arity,← c.arity]
    exact c.regs.1
  have room : (c.plan.atSite place pages).scratch + r.sink.high ≤ pages * 16384 :=
    Nat.le_trans (Nat.add_le_add_left
      (Nat.le_trans width (e.provider.width_mono funded)) _) space.2
  obtain ⟨out,run,ok⟩ := run_sound (c.plan.atSite place pages) rs args steps cells frames calls mem c.safe positive len
    (count.trans c.readers.symm) params (by change _ ≤ c.plan.limit; rwa [c.limit])
    address space.1 loaded logical room
  have valid : c.plan.result < c.plan.slots := by
    rw [c.slots]
    exact slot_lt _ _ _ c.result
  refine ⟨out,run,ok,ok.result valid,?_,ok.payload address⟩
  rw [ok.header 4 (by change 4 < 4 + c.plan.readers; omega)]
  simp only [start,initial_env]
  rfl

theorem prepared_sound {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (funded : span (sizes rs) ≤ e.limit)
    (loaded : Staged c.plan mem rs)
    (logical : c.plan.body.eval rs (initial rs args steps cells frames calls) = some r)
    (width : r.sink.high ≤ e.provider.width (span (sizes rs))) :
    let before := start rs args steps cells frames calls mem
    ∃ out, run c.plan before = some out ∧ Result c.plan before (sizes rs) r out
      (c.plan.body.spent rs (initial rs args steps cells frames calls)) ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      slice out.mem ((BitVec.ofNat 32 (4 * c.plan.scratch)).toNat / 4) (out.env c.plan.slots).toNat =
        r.output.reverse :=
  placed_sound c c.plan.placement c.plan.pages c.address c.memory.2 rs args steps cells frames calls
    mem len count arity funded loaded logical width

end Lorenz.Plugin.Memory
