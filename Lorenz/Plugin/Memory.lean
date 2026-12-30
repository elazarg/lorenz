import Lorenz.Plugin.Machine
import Lorenz.Plugin.Prepare

/-!
# One simulation for results, access masks and the instruction meter

Given a successful logical pass, the physical machine follows the same
path for every mask covering the initialized readers, scratch stores and
updates between the current checkpoint and count. The induction maintains
the word values and the price of the path together.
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

/-- Each initialized reader fits in memory, either below or above every
word the pass can write. Read-only inputs need no mutual separation. -/
def Separate (p : Plan) (rs : Stream.Readers) (width : Nat) : Prop :=
  ∀ r, r < p.readers →
    let n := (Stream.readAt rs r).length
    p.base r + n ≤ p.pages * 16384 ∧
      (p.base r + n ≤ p.scratch ∨ p.scratch + width ≤ p.base r)

theorem Separate.mono {rs : Stream.Readers} {width high : Nat}
    (h : Separate p rs width) (fits : high ≤ width) : Separate p rs high := by
  intro r valid
  obtain ⟨room,side⟩ := h r valid
  exact ⟨room,side.imp_right (Nat.le_trans (Nat.add_le_add_left fits _))⟩

private theorem size_at (rs : Stream.Readers) (r : Nat) :
    (sizes rs)[r]?.getD 0 = (Stream.readAt rs r).length := by
  simp only [sizes,Stream.readAt,List.getElem?_map]
  cases rs[r]? <;> rfl

/-- A dense layout places every initialized prefix below scratch, even
when adjacent readers have different or zero capacities. -/
theorem dense_end {rs : Stream.Readers} (dense : p.placement = .dense)
    (count : rs.length = p.readers) (size : Within (sizes rs) p.limit p.caps)
    {r : Nat} (valid : r < p.readers) :
    p.base r + (Stream.readAt rs r).length ≤ p.scratch := by
  simpa only [Plan.base,Plan.scratch,dense,sizes_length,count,size_at] using
    Caps.end_le size (i := r) (by rwa [sizes_length,count])

theorem Separate.of_dense {rs : Stream.Readers} {width : Nat}
    (dense : p.placement = .dense) (count : rs.length = p.readers)
    (size : Within (sizes rs) p.limit p.caps)
    (room : p.scratch + width ≤ p.pages * 16384) : Separate p rs width := by
  intro r valid
  have below := dense_end dense count size valid
  exact ⟨Nat.le_trans below (Nat.le_trans (Nat.le_add_right ..) room),.inl below⟩

theorem Agrees.input {rs : Stream.Readers} (ok : Agrees p before s m)
    (loaded : Staged p before.mem rs) (layout : Separate p rs s.sink.high) :
    Staged p m.mem rs := by
  intro reader valid i v hv
  have lt := (List.getElem?_eq_some_iff.mp hv).choose
  have side := (layout reader valid).2
  exact (ok.untouched _ (by omega)).trans (loaded reader valid _ _ hv)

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

/-- Overwriting a represented word preserves the entire prefix, with
the replacement visible at its delivery index. -/
theorem Contains.set {mem : Words} {xs : List Word} {base i : Nat}
    (ok : Contains mem base xs) (live : i < xs.length) (x : Word) :
    Contains (Wasm.store mem (base+i) x) base (xs.set i x) := by
  intro j v hit
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self live] at hit
    cases hit
    simp [Wasm.store]
  · rw [List.getElem?_set_ne eq] at hit
    rw [Wasm.store,ite_eq_right (by omega)]
    exact ok _ _ hit

private def overwrite (m : Machine) (p : Plan) (i : Nat) (v : Word) : Machine :=
  {m with mem := Wasm.store m.mem (p.scratch+i) v}

private theorem Agrees.put (ok : Agrees p before s m) {i : Nat}
    (lo : s.sink.mark ≤ i) (hi : i < s.sink.size) (v : Word) :
    Agrees p before {s with sink := s.sink.put i v} (overwrite m p i v) where
  locals := ok.locals
  header := ok.header
  count := ok.count
  mark := ok.mark
  scratch := by
    have live : i < s.output.reverse.length := by
      rwa [List.length_reverse,State.output,s.sink.length_eq]
    simpa only [overwrite,State.output,s.sink.put_data i v lo hi] using ok.scratch.set live v
  stop := ok.stop
  untouched j hj := by
    have := Nat.lt_of_lt_of_le hi s.sink.bounded
    change j < p.scratch ∨ p.scratch + s.sink.high ≤ j at hj
    change Wasm.store m.mem (p.scratch+i) v j = _
    rw [Wasm.store,ite_eq_right (by omega),ok.untouched _ hj]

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
    simpa only [push,Machine.inc,Machine.set,State.output,Stream.Sink.push_data,List.length_reverse,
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
  layout : Separate p rs width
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

private theorem Keeps.down {n : Nat} (h : Keeps p (cur+n) m t) : Keeps p cur m t :=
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

private theorem load_eq (ok : Agrees d.p d.before s m) (fits : s.sink.high ≤ d.width)
    {a : Access} (watch : Allowed d a)
    {reader : Nat} (valid : reader < d.p.readers)
    {v : Word} (hit : (Stream.readAt d.rs reader)[(m.env cur).toNat]? = some v) :
    m.load d.p a reader cur = some v := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have bound := (d.layout reader valid).1
  have loc := (address_exact (base := d.p.base reader) (i := m.env cur) d.pages (by omega)).word
  have val := ok.input d.loaded (d.layout.mono fits) reader valid _ _ hit
  have allow := watch.1 reader valid (m.env cur).toNat (by rwa [size_at])
  simp [Machine.load,loc,allow,val]

private theorem emit_eq (ok : Agrees d.p d.before s m) {a : Access} (watch : Allowed d a)
    (fits : s.sink.size < d.width) (v : Word) :
    m.emit d.p a v = some (push m d.p s.sink.size v) := by
  have bound : d.p.scratch + (m.env d.p.slots).toNat < d.p.pages * 16384 := by
    rw [ok.count]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left fits _) d.room
  have loc := (address_exact d.pages bound).word
  rw [ok.count] at loc
  simp [Machine.emit,loc,watch.2.1 _ fits,push]

private theorem pendingAt_eq (ok : Agrees d.p d.before s m)
    (enabled : d.p.body.needsMark = true) {a : Access} (watch : Allowed d a)
    {k : Word} (saved : m.env cur = k) (lo : s.sink.mark ≤ k.toNat)
    (hi : k.toNat < s.sink.size) (fits : s.sink.high ≤ d.width) :
    m.pendingAt d.p a cur = some (d.p.scratch+k.toNat) := by
  have bound := Nat.le_trans s.sink.bounded fits
  have room := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi bound) d.p.scratch) d.room
  have loc := (address_exact d.pages room).word
  simp [Machine.pendingAt,saved,loc,ok.mark enabled,ok.count,watch.2.2 _ _ _ lo hi bound]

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

private theorem store_cost (c : Cost) :
    storeCost c = ⟨c.ops + 8,max 2 (1+c.stack),c.control⟩ := by
  simp only [storeCost,addressedCost,appendCost]
  congr 1 <;> omega

private theorem pending_guard_cost (c : Cost) : pendingGuardCost c = updateTest c := by
  simp only [pendingGuardCost,Cost.unary,Cost.binary,updateTest]
  congr 1 <;> omega

/-- The load and local.set precede the second address. The final
store consumes the address and value before the success flag is set. -/
private theorem pending_hit_cost (c : Cost) :
    appendCost (appendCost (appendCost ⟨5,2,0⟩ (addressedCost c)) ⟨1,2,0⟩) ⟨2,1,0⟩ =
      updateHit c := by
  simp only [addressedCost,appendCost,updateHit]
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

private theorem Position.hit {r : Nat} {xs : List Word}
    (pos : Position d r cur xs m) (live : 0 < xs.length) :
    (Stream.readAt d.rs r)[(m.env cur).toNat]? = some (xs.headD 0) := by
  rw [← List.head?_drop,pos.2]
  cases xs with
  | nil => simp at live
  | cons => rfl

private theorem Position.same {r : Nat} {xs : List Word}
    (pos : Position d r cur xs m) (eq : t.env cur = m.env cur) :
    Position d r cur xs t := by
  unfold Position
  rw [eq]
  exact pos

private theorem Position.inc {r : Nat} {xs : List Word}
    (pos : Position d r cur xs m) (valid : r < d.p.readers) (live : 0 < xs.length)
    (eq : t.env cur = m.env cur) : Position d r cur xs.tail (t.inc cur) := by
  have size := pos.1
  have small : (m.env cur).toNat < 2^30 := by
    have := (d.layout r valid).1
    have := d.pages
    omega
  have next : ((t.inc cur).env cur).toNat = (m.env cur).toNat + 1 := by
    simp only [Machine.inc,Machine.set,Wasm.store,ite_true,eq,increment_exact small]
  unfold Position
  rw [next,← List.tail_drop,pos.2,List.length_tail]
  exact ⟨by omega,rfl⟩

/-- The number of outstanding visits is tied to the unconsumed suffixes.
Zip shares one position and keeps the shorter length in a second local.
Merge maintains two positions, even when both readers are the same.
A countdown samples its binding once. Only the private cursor tracks
remaining visits, so the body may freely overwrite the binding. -/
private def Progress (d : Setup) (tr : Traversal) (cur k : Nat) (rest : Tails) (m : Machine) : Prop :=
  match tr with
  | .each r _ => Position d r cur rest.1 m ∧ k = rest.1.length
  | .zip r q .. => Position d r cur rest.1 m ∧ Position d q cur rest.2 m ∧
    k = min rest.1.length rest.2.length ∧
      (m.env (cur+1)).toNat = min (Stream.readAt d.rs r).length (Stream.readAt d.rs q).length
  | .merge r q .. => Position d r cur rest.1 m ∧ Position d q (cur+1) rest.2 m ∧
    k = rest.1.length + rest.2.length
  | .times n => (m.env cur).toNat + k = n
  | .down .. => (m.env cur).toNat = k

variable {tr : Traversal} {k : Nat} {rest : Tails}

private theorem fuel_eq (safe : tr.scoped d.p.readers d.p.slots = true)
    (ok : Agrees d.p d.before s m) :
    tr.clamp m.env (tr.trips (fun r => (m.env (lenSlot r)).toNat)) = tr.fuel d.rs s := by
  cases tr <;> simp only [Traversal.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
  · exact length_eq ok safe.1
  · simp [Traversal.fuel,Traversal.clamp,Traversal.trips,Traversal.visits,Traversal.inputs,
      Traversal.count,length_eq ok safe.1,length_eq ok safe.2.1]
  · simp [Traversal.fuel,Traversal.clamp,Traversal.trips,Traversal.visits,Traversal.inputs,
      Traversal.count,length_eq ok safe.1.1,length_eq ok safe.1.2.1]
  · rfl
  · simp [Traversal.fuel,Traversal.clamp,Traversal.trips,Traversal.visits,Traversal.count,
      ok.locals _ safe.2.2]

private theorem Progress.done (pos : Progress d tr cur k rest m)
    (safe : tr.scoped d.p.readers d.p.slots = true) (ok : Agrees d.p d.before s m) :
    m.done tr cur = decide (k = 0) := by
  apply Bool.eq_iff_iff.mpr
  cases tr <;> simp only [Progress,Position,Traversal.scoped,Bool.and_eq_true,
    decide_eq_true_eq] at pos safe
  · simp [Machine.done,length_eq ok safe.1]
    omega
  · simp [Machine.done]
    omega
  · simp [Machine.done,length_eq ok safe.1.1,length_eq ok safe.1.2.1]
    omega
  · simp [Machine.done,BitVec.toNat_ofNat,Nat.mod_eq_of_lt safe]
    omega
  · simp only [Machine.done,decide_eq_true_eq]
    rw [← BitVec.toNat_inj,pos]
    rfl

private theorem Progress.resume (pos : Progress d tr cur k rest (m.next tr cur))
    (high : d.p.first ≤ cur) (kept : Keeps d.p (cur+tr.temps) m t) :
    Progress d tr cur k rest (t.next tr cur) := by
  have same := kept cur high (.inl (by cases tr <;> simp [Traversal.temps]))
  cases tr with
  | merge =>
    have other := kept (cur+1) (by omega) (.inl (by simp [Traversal.temps]))
    exact ⟨pos.1.same same,pos.2.1.same other,pos.2.2⟩
  | zip =>
    have other := kept (cur+1) (by omega) (.inl (by simp [Traversal.temps]))
    simp only [Progress,Position,Machine.next,Machine.inc,Machine.set,Wasm.store,ite_true,
      ite_eq_right (show cur+1 ≠ cur by omega),same,other] at pos ⊢
    exact pos
  | each | times | down =>
    simp only [Progress,Position,Machine.next,Machine.inc,Machine.set,Wasm.store,ite_true,same] at pos ⊢
    exact pos

private theorem toNat_min (x y : Word) : (min x y).toNat = min x.toNat y.toNat := by
  simp only [BitVec.min_def,BitVec.le_def,Nat.min_def]
  split <;> rfl

private theorem begin_loop (ok : Agrees d.p d.before s m)
    (safe : tr.scoped d.p.readers d.p.slots = true)
    (high : d.p.first ≤ cur) (space : cur + tr.temps ≤ d.p.locals) :
    Agrees d.p d.before s (m.startLoop tr cur) ∧ Keeps d.p cur m (m.startLoop tr cur) ∧
      Progress d tr cur (tr.fuel d.rs s) (tr.inputs d.rs) (m.startLoop tr cur) := by
  have one := ok.cursor d.reserved high 0
  have keep : Keeps d.p cur m (m.set cur 0) := Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,by
    cases tr <;> simp only [Traversal.temps] at space <;> omega⟩)
  cases tr with
  | merge =>
    simp only [Traversal.temps] at space
    have two := one.cursor d.reserved (cur := cur+1) (by omega) 0
    refine ⟨two,keep.trans (Keeps.set _ _ _ (.inr (by omega))),?_⟩
    simp [Progress,Position,Machine.startLoop,Machine.set,Wasm.store,Traversal.inputs,
      Traversal.fuel,Traversal.clamp,Traversal.visits,Traversal.count]
  | zip r q x y =>
    simp only [Traversal.temps] at space
    obtain ⟨vr,vq,_⟩ := of_decide_eq_true safe
    have two := one.cursor d.reserved (cur := cur+1) (by omega)
      (min (m.env (lenSlot r)) (m.env (lenSlot q)))
    refine ⟨two,keep.trans (Keeps.set _ _ _ (.inr (by omega))),?_⟩
    simp [Progress,Position,Machine.startLoop,Machine.set,Wasm.store,Traversal.inputs,
      Traversal.fuel,Traversal.clamp,Traversal.visits,Traversal.count,toNat_min,
      length_eq ok vr,length_eq ok vq]
  | each | times =>
    refine ⟨one,keep,?_⟩
    simp [Progress,Position,Machine.startLoop,Machine.set,Wasm.store,Traversal.inputs,
      Traversal.fuel,Traversal.clamp,Traversal.visits,Traversal.count]
  | down n i =>
    obtain ⟨cap,_,binding⟩ := of_decide_eq_true safe
    let value := min (BitVec.ofNat 32 n) (m.env i)
    refine ⟨ok.cursor d.reserved high value,Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,space⟩),?_⟩
    simp [Progress,Machine.startLoop,Machine.set,Wasm.store,Traversal.fuel,Traversal.clamp,
      Traversal.visits,Traversal.count,toNat_min,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,
      ok.locals _ binding]

private theorem next_loop (ok : Agrees d.p d.before s m)
    (high : d.p.first ≤ cur) (space : cur + tr.temps ≤ d.p.locals) :
    Agrees d.p d.before s (m.next tr cur) ∧ Keeps d.p cur m (m.next tr cur) := by
  cases tr with
  | merge | down => exact ⟨ok,Keeps.refl _⟩
  | each | zip | times =>
    simp only [Traversal.temps] at space
    exact ⟨ok.cursor d.reserved high _,Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,by omega⟩)⟩

/-- Writing a binding or temporary head cannot disturb either cursor. -/
private structure Bound (d : Setup) (cur : Nat) (start : Machine) (s : State) (m : Machine) : Prop where
  ok : Agrees d.p d.before s m
  keep : Keeps d.p cur start m
  one : m.env cur = start.env cur
  two : m.env (cur+1) = start.env (cur+1)

private theorem Agrees.bound (ok : Agrees d.p d.before s m) (cur : Nat) : Bound d cur m s m :=
  ⟨ok,Keeps.refl _,rfl,rfl⟩

private theorem Bound.bind (h : Bound d cur m s t) (high : d.p.first ≤ cur)
    {i : Nat} (valid : 4 + d.p.readers ≤ i ∧ i < d.p.slots) (v : Word) :
    Bound d cur m (s.write i v) (t.set i v) := by
  have := count_lt_first d.p
  refine ⟨h.ok.set valid v,h.keep.trans (Keeps.set _ _ _ (.inl (Nat.le_of_lt valid.2))),?_,?_⟩
  · simp [Machine.set,Wasm.store,show cur ≠ i by omega,h.one]
  · simp [Machine.set,Wasm.store,show cur + 1 ≠ i by omega,h.two]

private theorem Bound.head (h : Bound d cur m s t) (high : d.p.first ≤ cur)
    {i : Nat} (range : cur+2 ≤ i ∧ i < d.p.locals) (v : Word) : Bound d cur m s (t.set i v) := by
  refine ⟨h.ok.cursor d.reserved (by omega) v,h.keep.trans (Keeps.set _ _ _ (.inr (by omega))),?_,?_⟩
  · simp [Machine.set,Wasm.store,show cur ≠ i by omega,h.one]
  · simp [Machine.set,Wasm.store,show cur + 1 ≠ i by omega,h.two]

private def Advanced (d : Setup) (tr : Traversal) (cur k : Nat) (rest : Tails) (s : State)
    (m : Machine) (tail : Tails) (v : State) : Prop :=
  ∃ t, Agrees d.p d.before v t ∧ Keeps d.p cur m t ∧
    Progress d tr cur k tail (t.next tr cur) ∧
    ∀ a, Allowed d a → m.advance d.p a tr cur = some (t,tr.advanceFee rest s)

private theorem Bound.left {r q x y i : Nat} {e : Wasm.Expr} {v : State}
    (h : Bound d cur m v t) (high : d.p.first ≤ cur) (space : cur + 4 ≤ d.p.locals)
    (valid : r < d.p.readers) (live : 0 < rest.1.length)
    (pos : Progress d (.merge r q x y e i) cur (k+1) rest m)
    (act : ∀ a, Allowed d a → m.advance d.p a (.merge r q x y e i) cur =
      some (t.inc cur,(Traversal.merge r q x y e i).advanceFee rest s)) :
    Advanced d (.merge r q x y e i) cur k rest s m (rest.1.tail,rest.2) v := by
  obtain ⟨l,r',n⟩ := pos
  refine ⟨t.inc cur,h.ok.cursor d.reserved high _,
    h.keep.trans (Keeps.set _ _ _ (.inr (by omega))),⟨l.inc valid live h.one,?_,?_⟩,act⟩
  · apply r'.same
    simp [Machine.next,Machine.inc,Machine.set,Wasm.store,h.two]
  · simp only [List.length_tail]
    omega

private theorem Bound.right {r q x y i : Nat} {e : Wasm.Expr} {v : State}
    (h : Bound d cur m v t) (high : d.p.first ≤ cur) (space : cur + 4 ≤ d.p.locals)
    (valid : q < d.p.readers) (live : 0 < rest.2.length)
    (pos : Progress d (.merge r q x y e i) cur (k+1) rest m)
    (act : ∀ a, Allowed d a → m.advance d.p a (.merge r q x y e i) cur =
      some (t.inc (cur+1),(Traversal.merge r q x y e i).advanceFee rest s)) :
    Advanced d (.merge r q x y e i) cur k rest s m (rest.1,rest.2.tail) v := by
  obtain ⟨l,r',n⟩ := pos
  refine ⟨t.inc (cur+1),h.ok.cursor d.reserved (by omega) _,
    h.keep.trans (Keeps.set _ _ _ (.inr (by omega))),⟨?_,r'.inc valid live h.two,?_⟩,act⟩
  · apply l.same
    simp [Machine.next,Machine.inc,Machine.set,Wasm.store,h.one]
  · simp only [List.length_tail]
    omega

/-- A merge stores only existing heads. The physical comparison uses
private temporaries, leaving the shadowed logical registers unchanged. -/
private theorem merge_sound {r q x y i : Nat} {e : Wasm.Expr} {tail : Tails} {v : State}
    (high : d.p.first ≤ cur) (space : cur+4 ≤ d.p.locals)
    (safe : (Traversal.merge r q x y e i).scoped d.p.readers d.p.slots = true)
    (ok : Agrees d.p d.before s m) (fits : s.sink.high ≤ d.width)
    (pos : Progress d (.merge r q x y e i) cur (k+1) rest m)
    (step : (Traversal.merge r q x y e i).advance rest s k = some (tail,v)) :
    Advanced d (.merge r q x y e i) cur k rest s m tail v := by
  simp only [Traversal.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
  obtain ⟨⟨vr,vq,_,_,binding⟩,read⟩ := safe
  have l := pos.1
  have r' := pos.2.1
  have n := pos.2.2
  have sizeL := l.1
  have sizeR := r'.1
  let left := rest.1.headD 0
  let right := rest.2.headD 0
  by_cases live : 0 < rest.1.length
  · let ml := m.set (cur+2) left
    have saved : Bound d cur m s ml := (ok.bound cur).head high (by omega) left
    have go : (m.env cur).toNat < (m.env (lenSlot r)).toNat := by
      rw [length_eq ok vr]; omega
    have first (a) (watch : Allowed d a) : m.load d.p a r cur = some left :=
      load_eq ok fits watch vr (l.hit live)
    have yes : rest.1.isEmpty = false := by simp [List.length_pos_iff.mp live]
    by_cases more : 0 < rest.2.length
    · let mr := ml.set (cur+3) right
      have both : Bound d cur m s mr := saved.head high (by omega) right
      have has : (ml.env (cur+1)).toNat < (ml.env (lenSlot q)).toNat := by
        rw [length_eq saved.ok vq,saved.two]; omega
      have second (a) (watch : Allowed d a) : ml.load d.p a q (cur+1) = some right :=
        load_eq saved.ok fits watch vq ((r'.same saved.two).hit more)
      have yes' : rest.2.isEmpty = false := by simp [List.length_pos_iff.mp more]
      have valL : mr.env (cur+2) = left := by simp [mr,ml,Machine.set,Wasm.store]
      have valR : mr.env (cur+3) = right := by simp [mr,Machine.set,Wasm.store]
      let env := Wasm.store (Wasm.store s.env x left) y right
      have comp : (heads cur x y e).eval mr.env = e.eval env :=
        heads_eval read both.ok.locals valL valR
      have fee : (heads cur x y e).spent mr.env = e.spent env :=
        heads_spent read both.ok.locals valL valR
      simp only [Traversal.advance,yes,yes',Bool.false_eq_true,ite_false] at step
      change (e.eval env).bind _ = _ at step
      cases result : e.eval env with
      | none => simp [result] at step
      | some z =>
        have act (a) (watch : Allowed d a) :
            m.advance d.p a (.merge r q x y e i) cur = some
              ((if z = 0 then (mr.set i right).inc (cur+1) else (mr.set i left).inc cur),
                (Traversal.merge r q x y e i).advanceFee rest s) := by
          dsimp only [mr,ml] at has second comp valL valR fee ⊢
          simp only [Machine.advance,ite_eq_left go,first a watch,bind,Option.bind_some,
            ite_eq_left has,second a watch,comp,result,valL,valR,fee,Traversal.advanceFee,
            yes,yes',Bool.false_eq_true,ite_false]
          rfl
        by_cases zero : z = 0
        · simp only [result,Option.bind_some,ite_eq_left zero] at step
          cases step
          exact (both.bind high binding right).right high space vq more pos
            (fun a watch => by simpa only [ite_eq_left zero] using act a watch)
        · simp only [result,Option.bind_some,ite_eq_right zero] at step
          cases step
          exact (both.bind high binding left).left high space vr live pos
            (fun a watch => by simpa only [ite_eq_right zero] using act a watch)
    · have no : rest.2.isEmpty = true := by
        rw [List.isEmpty_iff,← List.length_eq_zero_iff]
        omega
      have done : ¬(ml.env (cur+1)).toNat < (ml.env (lenSlot q)).toNat := by
        rw [length_eq saved.ok vq,saved.two]; omega
      have value : ml.env (cur+2) = left := by simp [ml,Machine.set,Wasm.store]
      simp only [Traversal.advance,no,ite_true] at step
      cases step
      apply (saved.bind high binding left).left high space vr live pos
      intro a watch
      dsimp only [ml] at done value ⊢
      simp only [Machine.advance,ite_eq_left go,first a watch,bind,Option.bind_some,
        ite_eq_right done,value,Traversal.advanceFee,yes,no,Bool.false_eq_true,ite_false,ite_true]
      rfl
  · have more : 0 < rest.2.length := by omega
    have no : rest.1.isEmpty = true := by
      rw [List.isEmpty_iff,← List.length_eq_zero_iff]
      omega
    have yes : rest.2.isEmpty = false := by simp [List.length_pos_iff.mp more]
    have done : ¬(m.env cur).toNat < (m.env (lenSlot r)).toNat := by
      rw [length_eq ok vr]; omega
    have saved := (ok.bound cur).head high (i := cur+3) (by omega) right
    simp only [Traversal.advance,yes,no,Bool.false_eq_true,ite_false,ite_true] at step
    cases step
    apply (saved.bind high binding right).right high space vq more pos
    intro a watch
    have read : m.load d.p a q (cur+1) = some right := load_eq ok fits watch vq (r'.hit more)
    have value : (m.set (cur+3) right).env (cur+3) = right := by simp [Machine.set,Wasm.store]
    simp only [Machine.advance,ite_eq_right done,read,bind,Option.bind_some,value,
      Traversal.advanceFee,no,ite_true]
    rfl

private theorem advance_sound {tail : Tails} {v : State}
    (high : d.p.first ≤ cur) (space : cur+tr.temps ≤ d.p.locals)
    (safe : tr.scoped d.p.readers d.p.slots = true) (ok : Agrees d.p d.before s m)
    (fits : s.sink.high ≤ d.width) (pos : Progress d tr cur (k+1) rest m)
    (step : tr.advance rest s k = some (tail,v)) :
    Advanced d tr cur k rest s m tail v := by
  cases tr with
  | merge => exact merge_sound high space safe ok fits pos step
  | each r i =>
    obtain ⟨valid,binding⟩ := of_decide_eq_true safe
    obtain ⟨l,remaining⟩ := pos
    have live : 0 < rest.1.length := by omega
    cases step
    have out := (ok.bound cur).bind high binding (rest.1.headD 0)
    refine ⟨_,out.ok,out.keep,⟨l.inc valid live out.one,?_⟩,?_⟩
    · simp only [List.length_tail]
      omega
    · intro a watch
      simp only [Machine.advance,load_eq ok fits watch valid (l.hit live)]
      rfl
  | zip r q x y =>
    obtain ⟨vr,vq,xlo,xhi,bindY⟩ := of_decide_eq_true safe
    obtain ⟨l,r',remaining,cached⟩ := pos
    have live : 0 < rest.1.length := by omega
    have more : 0 < rest.2.length := by omega
    cases step
    have first := (ok.bound cur).bind high ⟨xlo,xhi⟩ (rest.1.headD 0)
    have out := first.bind high bindY (rest.2.headD 0)
    refine ⟨_,out.ok,out.keep,⟨l.inc vr live out.one,r'.inc vq more out.one,?_,?_⟩,?_⟩
    · simp only [List.length_tail]
      omega
    · have preserve (m : Machine) : (m.inc cur).env (cur+1) = m.env (cur+1) := by
        simp [Machine.inc,Machine.set,Wasm.store]
      simp only [Machine.next,preserve,out.two,cached]
    · intro a watch
      have second := load_eq first.ok fits watch vq ((r'.same first.one).hit more)
      simp only [Machine.advance,load_eq ok fits watch vr (l.hit live),bind,Option.bind_some,second]
      rfl
  | times n =>
    have small : n < 2^32 := of_decide_eq_true safe
    change (m.env cur).toNat + (k+1) = n at pos
    cases step
    refine ⟨m,ok,Keeps.refl _,?_,fun _ _ => rfl⟩
    have inc : (m.env cur + 1).toNat = (m.env cur).toNat + 1 := increment_fits (by omega)
    simp only [Progress,Machine.next,Machine.inc,Machine.set,Wasm.store,ite_true,inc]
    omega
  | down n i =>
    obtain ⟨_,binding⟩ := of_decide_eq_true safe
    change (m.env cur).toNat = k + 1 at pos
    let value := m.env cur - 1
    have dec : value.toNat = k := by
      have live : 0 < (m.env cur).toNat := by omega
      calc
        value.toNat = (m.env cur).toNat - 1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr live)
        _ = k := by rw [pos]; rfl
    cases step
    rw [← dec,BitVec.ofNat_toNat]
    have saved := ok.cursor d.reserved high value
    have kept : Keeps d.p cur m (m.set cur value) :=
      Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,space⟩)
    have out := (saved.bound cur).bind high binding value
    refine ⟨_,out.ok,kept.trans out.keep,?_,fun _ _ => rfl⟩
    change (((m.set cur value).set i value).env cur).toNat = value.toNat
    rw [out.one]
    simp [Machine.set,Wasm.store]

private theorem advance_sink {tail : Tails} {v : State}
    (step : tr.advance rest s k = some (tail,v)) : v.sink = s.sink := by
  cases tr with
  | each | zip | times | down => cases step; rfl
  | merge r q x y e i =>
    simp only [Traversal.advance] at step
    split at step
    · cases step; rfl
    split at step
    · cases step; rfl
    cases result : e.eval (Wasm.store (Wasm.store s.env x (rest.1.headD 0)) y (rest.2.headD 0))
    with
    | none => rw [result] at step; contradiction
    | some z =>
      simp only [result,bind,Option.bind_some] at step
      split at step <;> cases step <;> rfl

/-- One loop induction handles all traversals. The body keeps the
reserved cursor locals unchanged. A break consumes neither the next
visit nor the charge for its guard. -/
private theorem visits_sound {b : Code}
    (high : d.p.first ≤ cur) (space : cur + tr.temps ≤ d.p.locals)
    (safe : tr.scoped d.p.readers d.p.slots = true)
    (body : Sim d (cur+tr.temps) (b.meter d.rs)
      (fun a => executeMeter d.p a b (cur+tr.temps)))
    (k : Nat) (rest : Tails) (acc : Cost) :
    Sim d cur (fun s => meterVisits tr (b.meter d.rs) k rest s acc)
      (fun a m => loopMeter d.p a tr cur (executeMeter d.p a b (cur+tr.temps)) k m acc)
      (Progress d tr cur k rest) := by
  induction k generalizing rest acc with
  | zero =>
    intro s r fee run
    cases run
    refine ⟨Nat.le_refl _,?_⟩
    intro m ok pos _
    exact ⟨m,ok,Keeps.refl _,fun a _ => by simp [loopMeter,pos.done safe ok]⟩
  | succ k ih =>
    intro s r fee run
    dsimp only at run
    rw [meterVisits] at run
    generalize move : tr.advance rest s k = o at run
    rcases o with _ | ⟨tail,v⟩
    · simp at run
    dsimp only at run
    generalize step : b.meter d.rs v = pair at run
    rcases pair with ⟨(_ | u),spent⟩
    · simp at run
    obtain ⟨first,executeBody⟩ := body step
    rw [advance_sink move] at first
    let done := appendCost (appendCost acc (tr.advanceFee rest s))
      {spent with control := spent.control + 2}
    let more := {done with ops := done.ops + tr.back}
    have start {m : Machine} (known : Agrees d.p d.before s m)
        (pos : Progress d tr cur (k+1) rest m) (fit : u.sink.high ≤ d.width) :
        ∃ w, Agrees d.p d.before u w ∧ Keeps d.p cur m w ∧
          Progress d tr cur k tail (w.next tr cur) ∧ ∀ a, Allowed d a →
          loopMeter d.p a tr cur (executeMeter d.p a b (cur+tr.temps)) (k+1) m acc =
            if u.stopped then (some {w with stopped := false},done)
            else loopMeter d.p a tr cur (executeMeter d.p a b (cur+tr.temps))
              k (w.next tr cur) more := by
      obtain ⟨n,hn,advanceKeep,pending,advance⟩ :=
        advance_sound high space safe known (Nat.le_trans first fit) pos move
      obtain ⟨w,hw,keep,visitBody⟩ := executeBody hn trivial fit
      refine ⟨w,hw,advanceKeep.trans keep.down,pending.resume high keep,?_⟩
      intro a watch
      simp only [loopMeter,pos.done safe known,advance a watch,visitBody a watch,hw.stop,
        Nat.succ_ne_zero,decide_false,Bool.false_eq_true,ite_false]
      rfl
    cases halted : u.stopped with
    | true =>
      simp only [halted,ite_true,Prod.mk.injEq,Option.some.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨first,?_⟩
      intro m known pos fit
      obtain ⟨w,hw,keep,_,finish⟩ := start known pos fit
      exact ⟨_,hw.signal false,keep,fun a watch => (finish a watch).trans (ite_eq_left halted)⟩
    | false =>
      simp only [halted,Bool.false_eq_true,ite_false] at run
      obtain ⟨last,executeRest⟩ := ih tail more run
      refine ⟨Nat.le_trans first last,?_⟩
      intro m known pos fit
      obtain ⟨w,hw,keep,pending,visitBody⟩ := start known pos (Nat.le_trans last fit)
      obtain ⟨advanced,inc⟩ := next_loop hw high space
      obtain ⟨out,result,preserved,finish⟩ := executeRest advanced pending fit
      refine ⟨out,result,(keep.trans inc).trans preserved,?_⟩
      intro a watch
      simpa only [visitBody a watch,halted,Bool.false_eq_true,ite_false] using finish a watch

/-- A miss changes only the saved index and the hit flag. On a hit
the old-word binding cannot change the saved index. A read stops
there, and any replacement reaches exactly the same live word. -/
private theorem update_sound {old hit : Nat} {e : Wasm.Expr} {value : Option Wasm.Expr}
    (high : d.p.first ≤ cur) (inside : cur < d.p.locals) (enabled : d.p.body.needsMark = true)
    (binding : 4 + d.p.readers ≤ old ∧ old < d.p.slots)
    (flag : 4 + d.p.readers ≤ hit ∧ hit < d.p.slots)
    (read : readsBelow d.p.slots e = true) (write : value.all (readsBelow d.p.slots) = true) :
    Sim d cur ((Code.update e old value hit).meter d.rs)
      (fun a => executeMeter d.p a (.update e old value hit) cur) := by
  intro s r fee run
  rw [Code.meter,Code.meterWith] at run
  cases key : e.eval s.env with
  | none => simp [key] at run
  | some k =>
    have saved (m : Machine) : Keeps d.p cur m (m.set cur k) :=
      Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,inside⟩)
    have index (m : Machine) : (m.set cur k).env cur = k := by simp [Machine.set,Wasm.store]
    cases lookup : s.sink.pending? k.toNat with
    | none =>
      have miss := (s.sink.pending?_eq_none_iff _).mp lookup
      simp only [key,lookup,Prod.mk.injEq,Option.some.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨Nat.le_refl _,?_⟩
      intro m known _ _
      have tee := known.cursor d.reserved high k
      refine ⟨_,tee.set flag 0,(saved m).trans (Keeps.set _ _ _ (.inl (Nat.le_of_lt flag.2))),?_⟩
      intro a _
      simp only [executeMeter,Machine.update,eval_eq read known.locals,key,spent_eq read known.locals,
        tee.mark enabled,index,tee.count,ite_eq_right miss,pending_guard_cost,updateMiss]
    | some w =>
      obtain ⟨lo,hi,found⟩ := (s.sink.pending?_eq_some_iff _ _).mp lookup
      cases value with
      | none =>
        simp only [key,lookup,Prod.mk.injEq,Option.some.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        refine ⟨Nat.le_refl _,?_⟩
        intro m known _ fits
        have tee := known.cursor d.reserved high k
        have bound := (tee.bound cur).bind high binding w
        refine ⟨_,bound.ok.set flag 1,(saved m).trans
          (bound.keep.trans (Keeps.set _ _ _ (.inl (Nat.le_of_lt flag.2)))),?_⟩
        intro a watch
        have load := pendingAt_eq tee enabled watch (index m) lo hi fits
        have word := tee.scratch _ _ found
        simp only [executeMeter,Machine.update,eval_eq read known.locals,key,spent_eq read known.locals,
          tee.mark enabled,index,tee.count,ite_eq_left (And.intro lo hi),load,word,
          pending_guard_cost]
        rfl
      | some value =>
        have write : readsBelow d.p.slots value = true := write
        cases result : value.eval (s.write old w).env with
        | none => simp only [key,lookup,result,Prod.mk.injEq,reduceCtorEq,false_and] at run
        | some x =>
          simp only [key,lookup,result,Prod.mk.injEq,Option.some.injEq] at run
          obtain ⟨rfl,rfl⟩ := run
          refine ⟨Nat.le_refl _,?_⟩
          intro m known _ fits
          have tee := known.cursor d.reserved high k
          have bound := (tee.bound cur).bind high binding w
          have done := bound.ok.put lo hi x
          have kept : Keeps d.p cur m (overwrite ((m.set cur k).set old w) d.p k.toNat x) :=
            (saved m).trans bound.keep
          refine ⟨_,done.set flag 1,kept.trans (Keeps.set _ _ _ (.inl (Nat.le_of_lt flag.2))),?_⟩
          intro a watch
          have load := pendingAt_eq tee enabled watch (index m) lo hi fits
          have word := tee.scratch _ _ found
          have dest := pendingAt_eq bound.ok enabled watch (bound.one.trans (index m)) lo hi fits
          have store : ((m.set cur k).set old w).put d.p a cur x =
              some (overwrite ((m.set cur k).set old w) d.p k.toNat x) := by
            have room := Nat.lt_of_lt_of_le hi (Nat.le_trans s.sink.bounded fits)
            simp [Machine.put,dest,watch.2.1 _ room,overwrite]
          simp only [executeMeter,Machine.update,eval_eq read known.locals,key,spent_eq read known.locals,
            tee.mark enabled,index,tee.count,ite_eq_left (And.intro lo hi),load,word,
            eval_eq write bound.ok.locals,result,spent_eq write bound.ok.locals,store,
            pending_guard_cost,pending_hit_cost]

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
        load_eq tee (Nat.le_trans size fits) watch valid (by simpa [Machine.set,Wasm.store] using lookup)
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
  | update e old value hit =>
    rw [Code.temps] at space
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    obtain ⟨⟨⟨binding,flag⟩,read⟩,write⟩ := safe
    exact update_sound high space (marks rfl) binding flag read write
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
  | loop tr b ih =>
    rw [Code.temps] at space
    obtain ⟨allowed,good⟩ := Bool.and_eq_true_iff.mp safe
    have room : cur + tr.temps ≤ d.p.locals := by omega
    intro s r fee run
    obtain ⟨size,scan⟩ := visits_sound (b := b) high room allowed
      (ih (cur+tr.temps) good marks (by omega) (by omega))
      (tr.fuel d.rs s) (tr.inputs d.rs) tr.setup run
    refine ⟨size,?_⟩
    intro m known _ fits
    obtain ⟨ready,init,pos⟩ := begin_loop known allowed high room
    obtain ⟨t,ht,ct,finish⟩ := scan ready pos fits
    refine ⟨t,ht,init.trans ct,?_⟩
    intro a watch
    simpa only [executeMeter,fuel_eq allowed known] using finish a watch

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
  h.charged {} ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem Result.watched {ns : List Nat} {r : State} {out : Machine} {fee : Cost}
    (h : Result p before ns r out fee) :
    meter p before (regions p ns r.sink.high) = (some out,fee) :=
  h.charged _ (regions_cover ..)

theorem Result.checked {ns : List Nat} {r : State} {out : Machine} {fee : Cost}
    (h : Result p before ns r out fee) :
    run p before (regions p ns r.sink.high) = some out :=
  (meter_run p before (regions p ns r.sink.high)).symm.trans
    (congrArg Prod.fst h.watched)

/-- A successful logical pass runs on every memory containing the
initialized readers apart from the scratch prefix it actually uses. User locals, budgets, scratch contents
and the count and optional mark are recovered from the same machine. -/
theorem run_sound (p : Plan) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (safe : p.body.scoped p.readers p.slots = true) (positive : 0 < p.readers)
    (len : span (sizes rs) < 2^32) (count : rs.length = p.readers)
    (arity : 4 + p.readers + args.length ≤ p.slots) (layout : Separate p rs r.sink.high)
    (pages : p.pages ≤ 65536) (loaded : Staged p mem rs)
    (logical : p.body.eval rs (initial rs args steps cells frames calls) = some r)
    (room : p.scratch + r.sink.high ≤ p.pages * 16384) :
    let before := start rs args steps cells frames calls mem
    ∃ out, run p before = some out ∧ Result p before (sizes rs) r out
      (p.body.spent rs (initial rs args steps cells frames calls)) := by
  let before := start rs args steps cells frames calls mem
  let d : Setup := ⟨p,rs,before,r.sink.high,by omega,layout,pages,room,loaded,
    fun reader valid => length_at rs args steps cells frames calls reader (by rwa [count]) len⟩
  have billed : p.body.meter rs (initial rs args steps cells frames calls) =
      (some r,p.body.spent rs (initial rs args steps cells frames calls)) :=
    Prod.ext ((Code.meter_eval ..).trans logical) rfl
  obtain ⟨_,exec⟩ := simulate d p.body p.first safe id (Nat.le_refl _) (Nat.le_add_right ..) billed
  have init := initial_agrees p rs args steps cells frames calls mem positive count arity
  obtain ⟨ready,pre⟩ := init.afterGates (by omega)
  obtain ⟨out,done,kept,pass⟩ := exec ready trivial (Nat.le_refl _)
  have plain := pass {} ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  refine ⟨out,(meter_run ..).symm.trans (congrArg Prod.fst plain),done,pass,?_⟩
  intro i hi
  have lower : p.first ≤ i := by unfold Plan.locals at hi; omega
  exact (pre.trans kept) i lower (.inr hi)

/-- The simulation needs only the reservation at this site and a proof
that it covers the largest prefix written during this pass. -/
private theorem site_sound {e : Entry} (c : Prepared e) {reserve : Nat}
    (place : Placement) (pages : Nat)
    (address : (c.plan.atSite place pages).scratch < 2^30)
    (space : pages ≤ 65536 ∧ (c.plan.atSite place pages).scratch + reserve ≤ pages * 16384)
    (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length)
    (loaded : Staged (c.plan.atSite place pages) mem rs)
    (layout : Separate (c.plan.atSite place pages) rs (reserve))
    (logical : c.plan.body.eval rs (initial rs args steps cells frames calls) = some r)
    (high : r.sink.high ≤ reserve) :
    let p := c.plan.atSite place pages
    let before := start rs args steps cells frames calls mem
    ∃ out, run p before = some out ∧ Result p before (sizes rs) r out
      (c.plan.body.spent rs (initial rs args steps cells frames calls)) ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      slice out.mem ((BitVec.ofNat 32 (4 * p.scratch)).toNat / 4) (out.env c.plan.slots).toNat =
        r.output.reverse := by
  have positive : 0 < c.plan.readers := by rw [c.readers]; exact e.positive
  have params : 4 + c.plan.readers + args.length ≤ c.plan.slots := by
    rw [c.readers,arity,← c.arity]
    exact c.regs.1
  have room := Nat.le_trans (Nat.add_le_add_left high _) space.2
  obtain ⟨out,run,ok⟩ := run_sound (c.plan.atSite place pages) rs args steps cells frames calls mem
    c.safe positive len (count.trans c.readers.symm) params (layout.mono high) space.1 loaded
    logical room
  have valid : c.plan.result < c.plan.slots := by
    exact Nat.lt_of_lt_of_le (slot_lt _ _ _ c.result) c.slots
  refine ⟨out,run,ok,ok.result valid,?_,ok.payload address⟩
  rw [ok.header 4 (by change 4 < 4 + c.plan.readers; omega)]
  simp only [start,initial_env]
  rfl

/-- At any routed site the provider's bound at the initialized lengths
fits the reservation computed from its own reader capacities. -/
theorem routed_sound {e : Entry} (c : Prepared e)
    (place : Placement) (pages : Nat)
    (address : (c.plan.atSite place pages).scratch < 2^30)
    (space : pages ≤ 65536 ∧ (c.plan.atSite place pages).scratch + e.maxWidth ≤ pages * 16384)
    (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (size : Within (sizes rs) e.limit e.caps)
    (loaded : Staged (c.plan.atSite place pages) mem rs)
    (layout : Separate (c.plan.atSite place pages) rs e.maxWidth)
    (logical : c.plan.body.eval rs (initial rs args steps cells frames calls) = some r)
    (buffer : r.sink = (e.provider.pass rs args).1.sink) :
    let before := start rs args steps cells frames calls mem
    ∃ out, run (c.plan.atSite place pages) before = some out ∧ Result (c.plan.atSite place pages) before (sizes rs) r out
      (c.plan.body.spent rs (initial rs args steps cells frames calls)) ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      slice out.mem ((BitVec.ofNat 32 (4 * (c.plan.atSite place pages).scratch)).toNat / 4) (out.env c.plan.slots).toNat =
        r.output.reverse := by
  refine site_sound c place pages address space rs args steps cells frames calls mem len count arity
    loaded layout logical ?_
  rw [buffer]
  exact Nat.le_trans (e.pass_priced rs args).2 (Caps.width_le e.provider size)

/-- Under independent capacities the output reservation can be smaller
than the uniform maximum. The source pass supplies its bound at the
actual lengths, including words later discarded by a checkpoint. -/
theorem prepared_sound {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (funded : Within (sizes rs) e.limit e.caps)
    (loaded : Staged c.plan mem rs)
    (logical : c.plan.body.eval rs (initial rs args steps cells frames calls) = some r)
    (buffer : r.sink = (e.provider.pass rs args).1.sink) :
    let before := start rs args steps cells frames calls mem
    ∃ out, run c.plan before = some out ∧ Result c.plan before (sizes rs) r out
      (c.plan.body.spent rs (initial rs args steps cells frames calls)) ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      slice out.mem ((BitVec.ofNat 32 (4 * c.plan.scratch)).toNat / 4) (out.env c.plan.slots).toNat =
        r.output.reverse := by
  have layout := Separate.of_dense c.dense (count.trans c.readers.symm)
    (by rwa [c.limit,c.caps]) c.memory.2.2
  exact routed_sound c c.plan.placement c.plan.pages c.address c.memory.2
    rs args steps cells frames calls mem len count arity funded loaded layout logical buffer

end Lorenz.Plugin.Memory
