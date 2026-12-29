import Lorenz.Plugin.Prepare

/-!
# A single-reader pass in linear memory

Run the emitted statement macros against a flat array of aligned words.
Loads use a cursor local, stores use the emission count and a fixed byte
offset. Scalar operations use the WebAssembly expression semantics.

The same execution succeeds with a watch on every load and store. The
watch permits reads from initialized input and stores up to the largest
scratch prefix reached. Rolling back a segment reduces the visible
length. Its earlier stores still count toward the required space.
-/
namespace Lorenz.Plugin.Memory
open Wasm (Word Env)

abbrev Words := Nat → Word

structure Machine where
  env : Env
  mem : Words

/-- Word indices are relative to an aligned base, also in words. -/
def Contains (mem : Words) (base : Nat) (xs : List Word) : Prop :=
  ∀ i v, xs[i]? = some v → mem (base + i) = v

def slice (mem : Words) (base count : Nat) : List Word :=
  (List.range count).map fun i => mem (base + i)

theorem Contains.slice_eq {mem : Words} {base : Nat} {xs : List Word}
    (ok : Contains mem base xs) : slice mem base xs.length = xs := by
  apply List.ext_getElem
  · simp [slice]
  · intro i _ hi
    simpa [slice] using ok i _ (List.getElem?_eq_getElem hi)

theorem Contains.prefix {mem : Words} {base : Nat} {xs ys : List Word}
    (ok : Contains mem base xs) (shorter : ys <+: xs) : Contains mem base ys := by
  obtain ⟨tail,rfl⟩ := shorter
  intro i v hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  exact ok i v (by rwa [List.getElem?_append_left lt])

structure Access where
  load : Nat → Bool := fun _ => true
  store : Nat → Bool := fun _ => true

def regions (p : Plan) (input high : Nat) : Access :=
  ⟨fun i => decide (i < input), fun i => decide (p.limit ≤ i ∧ i < p.limit + high)⟩

/-- The shift is an i32 instruction. The memory instruction adds its
static offset to the unsigned address without modular reduction. -/
def byteAddress (base : Nat) (i : Word) : Nat := (i <<< 2).toNat + 4 * base

def index (pages base : Nat) (i : Word) : Option Nat :=
  let addr := byteAddress base i
  if addr + 4 ≤ pages * 65536 then some (addr / 4) else none

/-- Include all four bytes of the word, even on the last page. -/
structure Address (pages base : Nat) (i : Word) : Prop where
  shift : (i <<< 2).toNat = 4 * i.toNat
  offset : 4 * base < 2^32
  exactBytes : byteAddress base i = 4 * (base + i.toNat)
  capacity : byteAddress base i + 4 ≤ pages * 65536
  lastByte : byteAddress base i + 3 < 2^32
  word : index pages base i = some (base + i.toNat)

theorem address_exact {pages base : Nat} {i : Word}
    (pagesOK : pages ≤ 65536) (room : base + i.toNat < pages * 16384) :
    Address pages base i := by
  have shift : (i <<< 2).toNat = 4 * i.toNat := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  have address : byteAddress base i = 4 * (base + i.toNat) := by
    unfold byteAddress
    omega
  have fits : byteAddress base i + 4 ≤ pages * 65536 := by omega
  refine ⟨shift,by omega,address,fits,by omega,?_⟩
  rw [index,ite_eq_left fits,address,Nat.mul_div_cancel_left _ (by decide)]

theorem increment_exact {i : Word} (small : i.toNat < 2^30) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]

def Machine.set (m : Machine) (i : Nat) (v : Word) : Machine :=
  { m with env := Wasm.store m.env i v }

def Machine.inc (m : Machine) (i : Nat) : Machine := m.set i (m.env i + 1)

def Machine.load (m : Machine) (p : Plan) (a : Access) (cur : Nat) : Option Word := do
  let i ← index p.pages 0 (m.env cur)
  if a.load i then some (m.mem i) else none

def Machine.emit (m : Machine) (p : Plan) (a : Access) (v : Word) : Option Machine := do
  let i ← index p.pages p.limit (m.env p.slots)
  if a.store i then some ({ m with mem := Wasm.store m.mem i v }.inc p.slots) else none

theorem count_lt_first (p : Plan) : p.slots < p.first := by unfold Plan.first; omega

theorem mark_lt_first {p : Plan} (yes : p.body.needsMark = true) : p.slots + 1 < p.first := by
  rw [Plan.first,yes]
  exact Nat.lt_succ_self _

/-- Restore the saved length on zero. Otherwise advance the checkpoint.
Both operations leave the underlying scratch words untouched. -/
def Machine.settle (m : Machine) (p : Plan) (v : Word) : Machine :=
  if v = 0 then m.set p.slots (m.env (p.slots+1))
  else m.set (p.slots+1) (m.env p.slots)

theorem Machine.settle_env (m : Machine) (p : Plan) (v : Word) {j : Nat}
    (count : j ≠ p.slots) (mark : j ≠ p.slots + 1) : (m.settle p v).env j = m.env j := by
  unfold settle
  split <;> simp [Machine.set,Wasm.store,count,mark]

@[simp] theorem Machine.settle_mem (m : Machine) (p : Plan) (v : Word) :
    (m.settle p v).mem = m.mem := by
  unfold settle
  split <;> rfl

/-- Execute the exit test even on the final visit. The extra natural
counter bounds recursion and fails if the actual cursor fails to exit. -/
def loop (p : Plan) (a : Access) (cur dst : Nat) (body : Machine → Option Machine) :
    Nat → Machine → Option Machine
  | 0, m => if (m.env cur).toNat ≥ (m.env 0).toNat then some m else none
  | k+1, m => do
    if (m.env cur).toNat ≥ (m.env 0).toNat then return m
    let v ← m.load p a cur
    let t ← body (m.set dst v)
    loop p a cur dst body k (t.inc cur)

def execute (p : Plan) (a : Access) : Code → Nat → Machine → Option Machine
  | .skip, _, m => some m
  | .set i e, _, m => (e.eval m.env).map (m.set i)
  | .emit e, _, m => (e.eval m.env).bind (m.emit p a)
  | .finish e, _, m => (e.eval m.env).map (m.settle p)
  | .seq x y, cur, m => (execute p a x cur m).bind (execute p a y cur)
  | .branch e x y, cur, m => do
    if (← e.eval m.env) = 0 then execute p a y cur m else execute p a x cur m
  | .scan i b, cur, m =>
    loop p a cur i (execute p a b (cur+1)) (m.env 0).toNat (m.set cur 0)

def run (p : Plan) (m : Machine) (a : Access := {}) : Option Machine :=
  execute p a p.body p.first m

def start (xs args : List Word) (steps cells frames calls : Word) (mem : Words) : Machine :=
  ⟨(initial xs args steps cells frames calls).env,mem⟩

/-- The scratch output is ordered as the host will read it. Only the
logical pass stores this list in reverse order. -/
structure Agrees (p : Plan) (before : Machine) (s : State) (m : Machine) : Prop where
  locals : ∀ i, i < p.slots → m.env i = s.env i
  header : ∀ i, i < 5 → m.env i = before.env i
  count : (m.env p.slots).toNat = s.sink.size
  mark : p.body.needsMark = true → (m.env (p.slots+1)).toNat = s.sink.mark
  scratch : Contains m.mem p.limit s.output.reverse
  untouched : ∀ i, i < p.limit ∨ p.limit + s.sink.high ≤ i → m.mem i = before.mem i

variable {p : Plan} {before m t u : Machine} {s : State}

theorem Agrees.input {xs : List Word} (ok : Agrees p before s m)
    (loaded : Contains before.mem 0 xs) (size : xs.length ≤ p.limit) : Contains m.mem 0 xs := by
  intro i v hv
  have lt := (List.getElem?_eq_some_iff.mp hv).choose
  exact (ok.untouched _ (.inl (by omega))).trans (loaded _ _ hv)

theorem Agrees.result (ok : Agrees p before s m) (valid : p.result < p.slots) :
    m.env p.result = s.env p.result := ok.locals _ valid

/-- Resolve the pointer and count supplied to the host. The pointer must
fit even when the payload is empty and no store has run. -/
theorem Agrees.payload (ok : Agrees p before s m) (size : p.limit < 2^30) :
    slice m.mem ((BitVec.ofNat 32 (4 * p.limit)).toNat / 4) (m.env p.slots).toNat =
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
    (valid : 5 ≤ i ∧ i < p.slots) (v : Word) :
    Agrees p before (s.write i v) (m.set i v) where
  locals j hj := by simp [Machine.set,Wasm.store,ok.locals j hj]
  header j hj := by
    simp [Machine.set,Wasm.store,show j ≠ i by omega,ok.header j hj]
  count := by
    simpa [Machine.set,Wasm.store,show p.slots ≠ i by omega,State.write] using ok.count
  mark yes := by
    simpa [Machine.set,Wasm.store,show p.slots + 1 ≠ i by omega,State.write] using ok.mark yes
  scratch := ok.scratch
  untouched := ok.untouched

private theorem Agrees.cursor (ok : Agrees p before s m) {cur : Nat}
    (reserved : 5 ≤ p.slots) (high : p.first ≤ cur) (v : Word) :
    Agrees p before s (m.set cur v) := by
  have large := Nat.lt_of_lt_of_le (count_lt_first p) high
  refine ⟨?_,?_,?_,?_,ok.scratch,ok.untouched⟩
  · intro j hj
    simp [Machine.set,Wasm.store,show j ≠ cur by omega,ok.locals j hj]
  · intro j hj
    simp [Machine.set,Wasm.store,show j ≠ cur by omega,ok.header j hj]
  · simp [Machine.set,Wasm.store,Nat.ne_of_lt large,ok.count]
  · intro yes
    have lt := Nat.lt_of_lt_of_le (mark_lt_first yes) high
    simp [Machine.set,Wasm.store,Nat.ne_of_lt lt,ok.mark yes]

private def push (m : Machine) (p : Plan) (count : Nat) (v : Word) : Machine :=
  { m with mem := Wasm.store m.mem (p.limit + count) v }.inc p.slots

private theorem Agrees.emit (ok : Agrees p before s m) (reserved : 5 ≤ p.slots)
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
  untouched j hj := by
    change j < p.limit ∨ p.limit + max s.sink.high (s.sink.size+1) ≤ j at hj
    change Wasm.store m.mem (p.limit + s.sink.size) v j = _
    rw [Wasm.store,ite_eq_right (by omega),ok.untouched _ (by omega)]

private theorem Agrees.settle (ok : Agrees p before s m)
    (reserved : 5 ≤ p.slots) (enabled : p.body.needsMark = true) (v : Word) :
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
  untouched i hi := by
    rw [Machine.settle_mem]
    apply ok.untouched
    simpa only [Stream.Sink.finish_high] using hi

/-- The same input and final width apply inside every loop and branch. -/
private structure Setup where
  p : Plan
  xs : List Word
  before : Machine
  width : Nat
  reserved : 5 ≤ p.slots
  size : xs.length ≤ p.limit
  address : p.limit < 2^30
  pages : p.pages ≤ 65536
  room : p.limit + width ≤ p.pages * 16384
  loaded : Contains before.mem 0 xs
  length : (before.env 0).toNat = xs.length

private def Allowed (d : Setup) (a : Access) : Prop :=
  (∀ i, i < d.xs.length → a.load i = true) ∧
  (∀ j, j < d.width → a.store (d.p.limit + j) = true)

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

private theorem length_eq (ok : Agrees d.p d.before s m) :
    (m.env 0).toNat = d.xs.length := by
  rw [ok.header _ (by decide),d.length]

private theorem load_eq (ok : Agrees d.p d.before s m) {a : Access} (watch : Allowed d a)
    {v : Word} (hit : d.xs[(m.env cur).toNat]? = some v) :
    m.load d.p a cur = some v := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have size := d.size
  have room := d.room
  have loc := (address_exact (base := 0) (i := m.env cur) d.pages (by omega)).word
  have val := ok.input d.loaded d.size _ _ hit
  simp only [Nat.zero_add] at val loc
  simp [Machine.load,loc,watch.1 _ lt,val]

private theorem emit_eq (ok : Agrees d.p d.before s m) {a : Access} (watch : Allowed d a)
    (fits : s.sink.size < d.width) (v : Word) :
    m.emit d.p a v = some (push m d.p s.sink.size v) := by
  have bound : d.p.limit + (m.env d.p.slots).toNat < d.p.pages * 16384 := by
    rw [ok.count]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left fits _) d.room
  have loc := (address_exact d.pages bound).word
  rw [ok.count] at loc
  simp [Machine.emit,loc,watch.2 _ fits,push]

/-- Prove preservation and monotonicity together. The final high-water
mark covers every earlier store, including discarded segments. -/
private def Sim (d : Setup) (cur : Nat) (source : State → Option State)
    (target : Access → Machine → Option Machine) (ready : Machine → Prop := fun _ => True) : Prop :=
  ∀ {s r}, source s = some r → s.sink.high ≤ r.sink.high ∧
    ∀ {m}, Agrees d.p d.before s m → ready m → r.sink.high ≤ d.width →
      ∃ t, Agrees d.p d.before r t ∧ Keeps d.p cur m t ∧ ∀ a, Allowed d a → target a m = some t

private def Position (d : Setup) (cur : Nat) (rest : List Word) (m : Machine) : Prop :=
  (m.env cur).toNat + rest.length = d.xs.length ∧ d.xs.drop (m.env cur).toNat = rest

private theorem visits_sound {i : Nat} {b : Code}
    (high : d.p.first ≤ cur) (inside : cur < d.p.locals) (valid : 5 ≤ i ∧ i < d.p.slots)
    (body : Sim d (cur+1) (b.eval d.xs) (fun a => execute d.p a b (cur+1)))
    (rest : List Word) :
    Sim d cur (visits i (b.eval d.xs) rest)
      (fun a => loop d.p a cur i (execute d.p a b (cur+1)) rest.length)
      (Position d cur rest) := by
  induction rest with
  | nil =>
    intro s r run
    cases run
    refine ⟨Nat.le_refl _,?_⟩
    intro m known pos _
    refine ⟨m,known,Keeps.refl _,?_⟩
    intro a _
    have done : (m.env cur).toNat ≥ (m.env 0).toNat := by
      rw [length_eq known]
      exact Nat.le_of_eq pos.1.symm
    simp only [List.length_nil,loop,ite_eq_left done]
  | cons v vs ih =>
    intro s r run
    rw [visits] at run
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨first,executeBody⟩ := body one
    obtain ⟨tail,executeRest⟩ := ih more
    refine ⟨Nat.le_trans first tail,?_⟩
    intro m known pos fit
    obtain ⟨n,remaining⟩ := pos
    rw [List.length_cons] at n
    have hit : d.xs[(m.env cur).toNat]? = some v := by
      rw [← List.head?_drop,remaining]
      rfl
    obtain ⟨w,hw,keep,visit⟩ := executeBody (known.set valid v) trivial (Nat.le_trans tail fit)
    have same : w.env cur = m.env cur := by
      rw [keep cur high (.inl (Nat.lt_succ_self _))]
      have := count_lt_first d.p
      simp [Machine.set,Wasm.store,show cur ≠ i by omega]
    have next : ((w.inc cur).env cur).toNat = (m.env cur).toNat + 1 := by
      have size := d.size
      have small := d.address
      simp only [Machine.inc,Machine.set,Wasm.store,ite_true,same]
      exact increment_exact (by omega)
    have pos' : Position d cur vs (w.inc cur) := by
      unfold Position
      rw [next,← List.tail_drop,remaining,List.tail_cons]
      exact ⟨by omega,rfl⟩
    have advanced : Agrees d.p d.before u (w.inc cur) := hw.cursor d.reserved high _
    obtain ⟨last,result,preserved,finish⟩ := executeRest advanced pos' fit
    have init : Keeps d.p cur m (m.set i v) := Keeps.set _ _ _ (.inl (Nat.le_of_lt valid.2))
    have inc : Keeps d.p cur w (w.inc cur) := Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,inside⟩)
    refine ⟨last,result,((init.trans keep.down).trans inc).trans preserved,?_⟩
    intro a watch
    have test : ¬(m.env cur).toNat ≥ (m.env 0).toNat := by
      rw [length_eq known]
      omega
    simp only [List.length_cons,loop,ite_eq_right test,bind,Option.bind_some,
      load_eq known watch hit,visit a watch,finish a watch]

private theorem simulate (d : Setup) (b : Code) (cur : Nat) (safe : b.scoped d.p.slots = true)
    (marks : b.needsMark = true → d.p.body.needsMark = true)
    (high : d.p.first ≤ cur) (space : cur + b.scans ≤ d.p.locals) :
    Sim d cur (b.eval d.xs) (fun a => execute d.p a b cur) := by
  induction b generalizing cur with
  | skip =>
    intro s r run
    cases run
    exact ⟨Nat.le_refl _,fun {_} h _ _ => ⟨_,h,Keeps.refl _,fun _ _ => rfl⟩⟩
  | set i e =>
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    intro s r run
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp run
    refine ⟨Nat.le_refl _,?_⟩
    intro m known _ _
    refine ⟨m.set i v,known.set safe.1 v,Keeps.set _ _ _ (.inl (Nat.le_of_lt safe.1.2)),?_⟩
    intro a _
    simp [execute,eval_eq safe.2 known.locals,value]
  | emit e =>
    intro s r run
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp run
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
      simp [execute,eval_eq read known.locals,value,emit_eq known watch room]
  | finish e =>
    intro s r run
    obtain ⟨v,value,rfl⟩ := Option.map_eq_some_iff.mp run
    have enabled := marks rfl
    refine ⟨Nat.le_of_eq (s.sink.finish_high v).symm,?_⟩
    intro m known _ _
    refine ⟨m.settle d.p v,known.settle d.reserved enabled v,?_,?_⟩
    · intro j hj _
      have := mark_lt_first enabled
      exact Machine.settle_env _ _ _ (by omega) (by omega)
    · intro a _
      have read : readsBelow d.p.slots e = true := safe
      simp [execute,eval_eq read known.locals,value]
  | seq x y hx hy =>
    rw [Code.scans] at space
    rw [Code.needsMark,Bool.or_eq_true] at marks
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    intro s r run
    obtain ⟨u,one,two⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨first,executeX⟩ := hx cur left (fun yes => marks (.inl yes)) high (by omega) one
    obtain ⟨last,executeY⟩ := hy cur right (fun yes => marks (.inr yes)) high (by omega) two
    refine ⟨Nat.le_trans first last,?_⟩
    intro m known _ fits
    obtain ⟨t,ht,ct,executeT⟩ := executeX known trivial (Nat.le_trans last fits)
    obtain ⟨w,hw,cw,executeW⟩ := executeY ht trivial fits
    refine ⟨w,hw,ct.trans cw,?_⟩
    intro a watch
    simp [execute,executeT a watch,executeW a watch]
  | branch e x y hx hy =>
    rw [Code.scans] at space
    rw [Code.needsMark,Bool.or_eq_true] at marks
    simp only [Code.scoped,Bool.and_eq_true] at safe
    obtain ⟨⟨read,left⟩,right⟩ := safe
    intro s r run
    rw [Code.eval] at run
    obtain ⟨v,value,taken⟩ := Option.bind_eq_some_iff.mp run
    have selected : Sim d cur (fun s => if v = 0 then y.eval d.xs s else x.eval d.xs s)
        (fun a m => if v = 0 then execute d.p a y cur m else execute d.p a x cur m) := by
      by_cases zero : v = 0
      · simp only [ite_eq_left zero]
        exact hy cur right (fun yes => marks (.inr yes)) high (by omega)
      · simp only [ite_eq_right zero]
        exact hx cur left (fun yes => marks (.inl yes)) high (by omega)
    obtain ⟨size,exec⟩ := selected taken
    refine ⟨size,?_⟩
    intro m known _ fits
    obtain ⟨t,ht,ct,finish⟩ := exec known trivial fits
    refine ⟨t,ht,ct,?_⟩
    intro a watch
    simp only [execute,eval_eq read known.locals,value,bind,Option.bind_some]
    exact finish a watch
  | scan i b ih =>
    rw [Code.scans] at space
    simp only [Code.scoped,Bool.and_eq_true,decide_eq_true_eq] at safe
    have inside : cur < d.p.locals := by omega
    intro s r run
    obtain ⟨size,scan⟩ := visits_sound (b := b) high inside safe.1
      (ih (cur+1) safe.2 marks (by omega) (by omega)) d.xs run
    refine ⟨size,?_⟩
    intro m known _ fits
    have pos : Position d cur d.xs (m.set cur 0) := by
      simp [Position,Machine.set,Wasm.store]
    obtain ⟨t,ht,ct,finish⟩ := scan (known.cursor d.reserved high 0) pos fits
    have init : Keeps d.p cur m (m.set cur 0) := Keeps.set _ _ _ (.inr ⟨Nat.le_refl _,inside⟩)
    refine ⟨t,ht,init.trans ct,?_⟩
    intro a watch
    simp only [execute,length_eq known,finish a watch]

private theorem initial_agrees (p : Plan) (xs args : List Word) (steps cells frames calls : Word)
    (mem : Words) (arity : args.length + 5 ≤ p.slots) :
    let m := start xs args steps cells frames calls mem
    Agrees p m (initial xs args steps cells frames calls) m := by
  let values := [BitVec.ofNat 32 xs.length,steps,cells,frames,calls] ++ args
  have empty (i : Nat) (h : p.slots ≤ i) :
      ((start xs args steps cells frames calls mem).env i).toNat = 0 := by
    have length : values.length ≤ i := by simp [values]; omega
    simp only [start,initial_env]
    change (values[i]?.getD (0 : Word)).toNat = 0
    rw [List.getElem?_eq_none length]
    rfl
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,empty _ (Nat.le_refl _),
    fun _ => empty _ (Nat.le_succ _),?_,fun _ _ => rfl⟩
  intro i v hit
  cases hit

/-- The ordinary execution agrees with an execution that traps on
any load or store outside its exact permitted word interval. -/
structure Result (p : Plan) (before : Machine) (r : State) (out : Machine) : Prop
    extends Agrees p before r out where
  checked : run p before (regions p (before.env 0).toNat r.sink.high) = some out
  outside : ∀ i, p.locals ≤ i → out.env i = before.env i

/-- A successful logical pass with enough room runs on every memory
containing the initialized input. User locals, budgets, scratch contents
and the count and optional mark are recovered from the same machine. -/
theorem run_sound (p : Plan) (xs args : List Word) (steps cells frames calls : Word)
    (mem : Words) {r : State} (safe : p.body.scoped p.slots = true)
    (arity : args.length + 5 ≤ p.slots) (size : xs.length ≤ p.limit)
    (address : p.limit < 2^30) (pages : p.pages ≤ 65536) (loaded : Contains mem 0 xs)
    (logical : p.body.eval xs (initial xs args steps cells frames calls) = some r)
    (room : p.limit + r.sink.high ≤ p.pages * 16384) :
    let before := start xs args steps cells frames calls mem
    ∃ out, run p before = some out ∧ Result p before r out := by
  let before := start xs args steps cells frames calls mem
  have length : (before.env 0).toNat = xs.length := by
    simp only [before,start,initial_env]
    change (BitVec.ofNat 32 xs.length).toNat = xs.length
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let d : Setup := ⟨p,xs,before,r.sink.high,by omega,size,address,pages,room,loaded,length⟩
  obtain ⟨_,exec⟩ := simulate d p.body p.first safe id (Nat.le_refl _) (Nat.le_refl _) logical
  obtain ⟨out,done,kept,pass⟩ := exec (initial_agrees p xs args steps cells frames calls mem arity)
    trivial (Nat.le_refl _)
  refine ⟨out,pass {} ⟨fun _ _ => rfl,fun _ _ => rfl⟩,done,?_,?_⟩
  · rw [length]
    apply pass
    constructor
    · intro i hi
      exact decide_eq_true hi
    · intro j hj
      exact decide_eq_true ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩
  · intro i hi
    have lower : p.first ≤ i := by unfold Plan.locals at hi; omega
    exact kept i lower (.inr hi)

/-- Discharge the layout obligations using preparation and a logical
pass bound. These three readbacks feed the terminal decision and call. -/
theorem prepared_sound {e : Entry} (c : Prepared e) (xs args : List Word)
    (steps cells frames calls : Word) (mem : Words) {r : State}
    (arity : args.length = e.provider.params.length) (size : xs.length ≤ e.limit)
    (loaded : Contains mem 0 xs)
    (logical : c.plan.body.eval xs (initial xs args steps cells frames calls) = some r)
    (width : r.sink.high ≤ e.provider.width xs.length) :
    let before := start xs args steps cells frames calls mem
    ∃ out, run c.plan before = some out ∧ Result c.plan before r out ∧
      out.env c.plan.result = r.env c.plan.result ∧ out.env 4 = calls ∧
      slice out.mem ((BitVec.ofNat 32 (4 * c.plan.limit)).toNat / 4) (out.env c.plan.slots).toNat =
        r.output.reverse := by
  have params : args.length + 5 ≤ c.plan.slots := by
    rw [arity,Nat.add_comm,← c.arity]
    exact c.regs.1
  have limit : c.plan.limit < 2^30 := c.limit.symm ▸ c.address
  have space : c.plan.limit + r.sink.high ≤ c.plan.pages * 16384 := by
    rw [c.limit]
    have budget := c.memory.2.2
    rw [Entry.room_eval] at budget
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.le_trans width (e.provider.width_mono size)) _) budget
  obtain ⟨out,run,ok⟩ := run_sound c.plan xs args steps cells frames calls mem c.safe params
    (by rwa [c.limit]) limit c.memory.2.1 loaded logical space
  have valid : c.plan.result < c.plan.slots := by
    rw [c.slots]
    exact slot_lt _ _ _ c.result
  refine ⟨out,run,ok,ok.result valid,?_,ok.payload limit⟩
  rw [ok.header 4 (by decide)]
  simp only [start,initial_env]
  rfl

end Lorenz.Plugin.Memory
