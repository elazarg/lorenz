import Lorenz.Plugin.Plan
import Lorenz.Plugin.Meter

/-!
# A pass over disjoint inputs in linear memory

Run the emitted statement macros against a flat array of aligned words.
Loads use each selected reader's base and cursor local. A probe saves
its index in the next available cursor and checks the unsigned bound
before computing an address. Emissions append at the scratch count.
An update borrows one word in the currently pending segment.

The same execution succeeds with a watch on every load and store. The
reader mask permits reads from initialized input. The store mask covers
the largest scratch prefix reached, including discarded segments. A
separate watch checks each pending load and any replacement store
against the current checkpoint and length.
-/
namespace Lorenz.Plugin.Memory
open Wasm (Word Env Cost)

abbrev Words := Nat → Word

structure Machine where
  env : Env
  mem : Words
  /-- Pending branch to the nearest scan exit. It uses no guest local. -/
  stopped : Bool := false

/-- Word indices are relative to an aligned base, also in words. -/
def Contains (mem : Words) (base : Nat) (xs : List Word) : Prop :=
  ∀ i v, xs[i]? = some v → mem (base + i) = v

/-- The host initializes a prefix of each reader's reserved region. -/
def Staged (p : Plan) (mem : Words) (rs : Stream.Readers) : Prop :=
  ∀ r, r < p.readers → Contains mem (p.base r) (Stream.readAt rs r)

/-- A uniform reader pair leaves a full stride after the first input,
even when only a short prefix of that region is initialized. -/
theorem staged_pair {p : Plan} {xs ys : List Word} {mem : Words} {stride : Nat}
    (count : p.readers = 2) (limit : p.limit = stride) (layout : p.placement = .dense)
    (uniform : p.caps = [])
    (left : Contains mem 0 xs) (right : Contains mem stride ys) :
    Staged p mem [xs,ys] := by
  intro i hi
  rw [count] at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simpa [Plan.base, layout, uniform, Stream.readAt] using left
  · simpa [Plan.base, layout, uniform, Stream.readAt, limit] using right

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
  /-- Relative checkpoint and length, then the absolute address in words. -/
  pending : Nat → Nat → Nat → Bool := fun _ _ _ => true

def regions (p : Plan) (ns : List Nat) (high : Nat) : Access :=
  ⟨fun i => (List.range p.readers).any fun r =>
      decide (p.base r ≤ i ∧ i < p.base r + ns[r]?.getD 0),
   fun i => decide (p.scratch ≤ i ∧ i < p.scratch + high),
   fun mark count i => decide (p.scratch + mark ≤ i ∧ i < p.scratch + count ∧ count ≤ high)⟩

/-- Padding between initialized reader prefixes is outside the load mask. -/
theorem regions_load_iff (p : Plan) (ns : List Nat) (high i : Nat) :
    (regions p ns high).load i = true ↔
      ∃ r, r < p.readers ∧ p.base r ≤ i ∧ i < p.base r + ns[r]?.getD 0 := by
  simp [regions, List.any_eq_true]

/-- An update may neither reach back into committed output nor use
discarded words, even when those words lie below the high-water mark. -/
theorem regions_pending_iff (p : Plan) (ns : List Nat) (high mark count i : Nat) :
    (regions p ns high).pending mark count i = true ↔
      p.scratch + mark ≤ i ∧ i < p.scratch + count ∧ count ≤ high :=
  decide_eq_true_iff

/-- Every initialized reader load, scratch store and pending access
needed by the execution must be allowed. -/
def Access.Covers (a : Access) (p : Plan) (ns : List Nat) (high : Nat) : Prop :=
  (∀ r, r < p.readers → ∀ i, i < ns[r]?.getD 0 → a.load (p.base r + i) = true) ∧
  (∀ j, j < high → a.store (p.scratch + j) = true) ∧
  (∀ mark count i, mark ≤ i → i < count → count ≤ high →
    a.pending mark count (p.scratch + i) = true)

theorem regions_cover (p : Plan) (ns : List Nat) (high : Nat) :
    (regions p ns high).Covers p ns high := by
  refine ⟨?_,?_,?_⟩
  · intro r hr i hi
    exact (regions_load_iff ..).mpr ⟨r,hr,Nat.le_add_right ..,Nat.add_lt_add_left hi _⟩
  · intro j hj
    exact decide_eq_true ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩
  · intro mark count i lo hi bound
    exact (regions_pending_iff ..).mpr ⟨Nat.add_le_add_left lo _,Nat.add_lt_add_left hi _,bound⟩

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

theorem increment_fits {i : Word} (small : i.toNat + 1 < 2^32) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt small]

theorem increment_exact {i : Word} (small : i.toNat < 2^30) :
    (i + 1).toNat = i.toNat + 1 := increment_fits (by omega)

def Machine.set (m : Machine) (i : Nat) (v : Word) : Machine :=
  { m with env := Wasm.store m.env i v }

def Machine.inc (m : Machine) (i : Nat) : Machine := m.set i (m.env i + 1)

def Machine.load (m : Machine) (p : Plan) (a : Access) (r cur : Nat) : Option Word := do
  let i ← index p.pages (p.base r) (m.env cur)
  if a.load i then some (m.mem i) else none

def Machine.emit (m : Machine) (p : Plan) (a : Access) (v : Word) : Option Machine := do
  let i ← index p.pages p.scratch (m.env p.slots)
  if a.store i then some ({ m with mem := Wasm.store m.mem i v }.inc p.slots) else none

/-- Form the actual aligned address and give the pending watch both
live bounds. A replacement repeats the check for its store after
binding the old word. -/
def Machine.pendingAt (m : Machine) (p : Plan) (a : Access) (cur : Nat) : Option Nat := do
  let i ← index p.pages p.scratch (m.env cur)
  if a.pending (m.env (p.slots+1)).toNat (m.env p.slots).toNat i then some i else none

/-- Overwriting a pending word leaves the emission and checkpoint
locals alone. The ordinary store mask applies to this write too. -/
def Machine.put (m : Machine) (p : Plan) (a : Access) (cur : Nat) (v : Word) : Option Machine := do
  let i ← m.pendingAt p a cur
  if a.store i then some {m with mem := Wasm.store m.mem i v} else none

/-- local.tee, the comparison with the mark, then the second
comparison above the first result and the final i32.and. -/
def pendingGuardCost (e : Cost) : Cost :=
  (e.unary.binary ⟨1,1,0⟩).binary ⟨3,2,0⟩

/-- Compute the byte address and keep it below the scalar expression. -/
def addressedCost (e : Cost) : Cost :=
  appendCost ⟨3,2,0⟩ {e with stack := 1 + e.stack}

/-- The tee saves the index once. Both unsigned bounds are tested
before either shift, so even a wrapping miss cannot reach memory. -/
def Machine.update (m : Machine) (p : Plan) (a : Access) (cur : Nat)
    (e : Wasm.Expr) (old : Nat) (value : Option Wasm.Expr) (hit : Nat) : Option Machine × Cost :=
  let cost := e.spent m.env
  match e.eval m.env with
  | none => (none,cost)
  | some k =>
    let t := m.set cur k
    let test := pendingGuardCost cost
    if (t.env (p.slots+1)).toNat ≤ k.toNat ∧ (t.env cur).toNat < (t.env p.slots).toNat then
      match t.pendingAt p a cur with
      | none => (none,test.enter ⟨4,2,0⟩)
      | some i =>
        let u := t.set old (t.mem i)
        match value with
        | none => (some (u.set hit 1),test.enter (appendCost ⟨5,2,0⟩ ⟨2,1,0⟩))
        | some value =>
          let ready := appendCost ⟨5,2,0⟩ (addressedCost (value.spent u.env))
          match value.eval u.env with
          | none => (none,test.enter ready)
          | some v =>
            let stored := appendCost ready ⟨1,2,0⟩
            match u.put p a cur v with
            | none => (none,test.enter stored)
            | some done => (some (done.set hit 1),test.enter (appendCost stored ⟨2,1,0⟩))
    else (some (t.set hit 0),test.enter ⟨2,1,0⟩)

/-- A pending read still consults the window watch. Disallowing every
store does not change its result or its bill, and all memory is preserved. -/
theorem Machine.read_only (m : Machine) (p : Plan) (a : Access) (cur : Nat)
    (e : Wasm.Expr) (old hit : Nat) :
    let r := m.update p a cur e old none hit
    m.update p {a with store := fun _ => false} cur e old none hit = r ∧
      ∀ t, r.1 = some t → t.mem = m.mem := by
  refine ⟨rfl, fun t ok => ?_⟩
  simp only [Machine.update] at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> cases ok; rfl
  · cases ok; rfl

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

/-- Zip computes its immutable stop position once. Merge keeps an
independent position and one temporary head for each reader. A countdown
samples its binding once, capped at the unsigned static limit. -/
def Machine.startLoop (m : Machine) (t : Traversal) (cur : Nat) : Machine :=
  match t with
  | .zip r s .. => (m.set cur 0).set (cur+1) (min (m.env (lenSlot r)) (m.env (lenSlot s)))
  | .merge .. => (m.set cur 0).set (cur+1) 0
  | .down n i => m.set cur (min (BitVec.ofNat 32 n) (m.env i))
  | _ => m.set cur 0

/-- Zip stops at the shorter input. Merge continues until both end. -/
def Machine.done (m : Machine) (t : Traversal) (cur : Nat) : Bool :=
  match t with
  | .each r _ => decide ((m.env cur).toNat ≥ (m.env (lenSlot r)).toNat)
  | .zip .. => decide ((m.env cur).toNat ≥ (m.env (cur+1)).toNat)
  | .merge r s .. =>
    decide ((m.env cur).toNat ≥ (m.env (lenSlot r)).toNat) &&
    decide ((m.env (cur+1)).toNat ≥ (m.env (lenSlot s)).toNat)
  | .times n => decide ((m.env cur).toNat ≥ (BitVec.ofNat 32 n).toNat)
  | .down .. => decide (m.env cur = 0)

/-- Perform the guarded loads in program order. On a merge with two
heads, the comparator sees the temporary head locals and pays for only
its evaluated path. A single remaining reader needs no comparison. -/
def Machine.advance (m : Machine) (p : Plan) (a : Access) (t : Traversal) (cur : Nat) :
    Option (Machine × Cost) :=
  match t with
  | .each r i => do
    let v ← m.load p a r cur
    return (m.set i v,⟨5,2,2⟩)
  | .zip r s x y => do
    let v ← m.load p a r cur
    let l := m.set x v
    let w ← l.load p a s cur
    return (l.set y w,⟨10,2,2⟩)
  | .times _ => some (m,⟨0,0,2⟩)
  | .down _ i =>
    let v := m.env cur - 1
    some ((m.set cur v).set i v,⟨5,2,2⟩)
  | .merge r s x y prefer item => do
    if (m.env cur).toNat < (m.env (lenSlot r)).toNat then
      let v ← m.load p a r cur
      let l := m.set (cur+2) v
      if (l.env (cur+1)).toNat < (l.env (lenSlot s)).toNat then
        let w ← l.load p a s (cur+1)
        let n := l.set (cur+3) w
        let e := heads cur x y prefer
        let d ← e.eval n.env
        let chosen := if d = 0 then (n.set item (n.env (cur+3))).inc (cur+1)
                      else (n.set item (n.env (cur+2))).inc cur
        return (chosen,mergeFee (e.spent n.env))
      else return ((l.set item (l.env (cur+2))).inc cur,⟨21,2,4⟩)
    else
      let w ← m.load p a s (cur+1)
      let n := m.set (cur+3) w
      return ((n.set item (n.env (cur+3))).inc (cur+1),⟨17,2,3⟩)

/-- Merge and countdown both update their private cursor before the body. -/
def Machine.next (m : Machine) (t : Traversal) (cur : Nat) : Machine :=
  match t with
  | .merge .. | .down .. => m
  | _ => m.inc cur

/-- A normal last visit reaches the final test. A break bypasses the
back edge and that test. The extra counter fails if a cursor overruns. -/
def loop (p : Plan) (a : Access) (t : Traversal) (cur : Nat) (body : Machine → Option Machine) :
    Nat → Machine → Option Machine
  | 0, m => if m.done t cur then some m else none
  | k+1, m => do
    if m.done t cur then return m
    let (u,_) ← m.advance p a t cur
    let v ← body u
    if v.stopped then return {v with stopped := false}
    loop p a t cur body k (v.next t cur)

def execute (p : Plan) (a : Access) : Code → Nat → Machine → Option Machine
  | .skip, _, m => some m
  | .stop, _, m => some {m with stopped := true}
  | .set i e, _, m => (e.eval m.env).map (m.set i)
  | .emit e, _, m => (e.eval m.env).bind (m.emit p a)
  | .finish e, _, m => (e.eval m.env).map (m.settle p)
  | .update e old value hit, cur, m => (m.update p a cur e old value hit).1
  | .seq x y, cur, m => (execute p a x cur m).bind fun t =>
    if t.stopped then some t else execute p a y cur t
  | .branch e x y, cur, m => do
    if (← e.eval m.env) = 0 then execute p a y cur m else execute p a x cur m
  | .probe r i e y n, cur, m => do
    let k ← e.eval m.env
    let t := m.set cur k
    if k.toNat < (t.env (lenSlot r)).toNat then
      let v ← t.load p a r cur
      execute p a y cur (t.set i v)
    else execute p a n cur t
  | .loop t b, cur, m =>
    loop p a t cur (execute p a b (cur+t.temps))
      (t.clamp m.env (t.trips fun r => (m.env (lenSlot r)).toNat)) (m.startLoop t cur)

/-- The longest-reader preamble leaves its temporary live in the guest.
Its instructions are accounted for by the gates. -/
def Machine.afterGates (m : Machine) (p : Plan) : Machine :=
  { m with env := p.gateEnv m.env }

def run (p : Plan) (m : Machine) (a : Access := {}) : Option Machine :=
  execute p a p.body p.first (m.afterGates p)

def start (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Words) : Machine :=
  ⟨(initial rs args steps cells frames calls).env,mem,false⟩

/-- Local zero holds the first length. Further lengths follow the four grants. -/
theorem length_at (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (r : Nat) (h : r < rs.length) (len : span (sizes rs) < 2^32) :
    ((initial rs args steps cells frames calls).env (lenSlot r)).toNat =
      (Stream.readAt rs r).length := by
  have small := Nat.lt_of_le_of_lt (Stream.length_readAt rs r _ (bounded rs)) len
  suffices eq : (initial rs args steps cells frames calls).env (lenSlot r) =
      BitVec.ofNat 32 (Stream.readAt rs r).length by
    rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [initial_env]
  cases rs with
  | nil => simp at h
  | cons xs rs =>
    cases r with
    | zero => rfl
    | succ r =>
      have hr : r < rs.length := Nat.lt_of_succ_lt_succ h
      rw [lenSlot, Nat.add_comm 5]
      change ((rs.map List.length).map (BitVec.ofNat 32) ++ args)[r]?.getD 0 =
        BitVec.ofNat 32 (rs[r]?.getD []).length
      rw [List.getElem?_append_left (by simpa using hr)]
      simp [List.getElem?_map, List.getElem?_eq_getElem hr]

def zero : Cost := ⟨0,0,0⟩

def chain (a : Option Machine × Cost) (k : Machine → Option Machine × Cost) :
    Option Machine × Cost :=
  match a.1 with
  | none => a
  | some m =>
    if m.stopped then a else
    let b := k m
    (b.1,appendCost a.2 b.2)

/-- Compute the byte address, leave it below the scalar expression,
then store the result and increment the count. -/
def storeCost (e : Cost) :=
  appendCost (addressedCost e) ⟨5,2,0⟩

/-- The current test is already included in the accumulator. The back
edge reserves the next test only when the body has not branched out.
The setup accounts for the maximum stack and control of every test. -/
def loopMeter (p : Plan) (a : Access) (t : Traversal) (cur : Nat)
    (body : Machine → Option Machine × Cost) : Nat → Machine → Cost → Option Machine × Cost
  | 0, m, c => (if m.done t cur then some m else none,c)
  | k+1, m, c =>
    if m.done t cur then (some m,c)
    else
      match m.advance p a t cur with
      | none => (none,c)
      | some (u,fee) =>
        let r := body u
        let done := appendCost (appendCost c fee) {r.2 with control := r.2.control + 2}
        match r.1 with
        | none => (none,r.2)
        | some v =>
          if v.stopped then (some {v with stopped := false},done)
          else loopMeter p a t cur body k (v.next t cur) {done with ops := done.ops + t.back}

def executeMeter (p : Plan) (a : Access) : Code → Nat → Machine → Option Machine × Cost
  | .skip, _, m => (some m,zero)
  | .stop, _, m => (some {m with stopped := true},⟨1,0,0⟩)
  | .set i e, cur, m => (execute p a (.set i e) cur m,(e.spent m.env).unary)
  | .emit e, cur, m => (execute p a (.emit e) cur m,storeCost (e.spent m.env))
  | .finish e, cur, m =>
    (execute p a (.finish e) cur m,(e.spent m.env).enter ⟨2,1,0⟩)
  | .update e old value hit, cur, m => m.update p a cur e old value hit
  | .seq x y, cur, m => chain (executeMeter p a x cur m) (executeMeter p a y cur)
  | .branch e x y, cur, m =>
    let testCost := e.spent m.env
    match e.eval m.env with
    | none => (none,testCost)
    | some v =>
      let b := if v = 0 then executeMeter p a y cur m else executeMeter p a x cur m
      (b.1,testCost.enter b.2)
  | .probe r i e y n, cur, m =>
    let c := e.spent m.env
    match e.eval m.env with
    | none => (none,c)
    | some k =>
      let t := m.set cur k
      if k.toNat < (t.env (lenSlot r)).toNat then
        match t.load p a r cur with
        | none => (none,probeTest c)
        | some v =>
          let b := executeMeter p a y cur (t.set i v)
          (b.1,(probeTest c).enter (probeHit b.2))
      else
        let b := executeMeter p a n cur t
        (b.1,(probeTest c).enter b.2)
  | .loop t b, cur, m =>
    loopMeter p a t cur (executeMeter p a b (cur+t.temps))
      (t.clamp m.env (t.trips fun r => (m.env (lenSlot r)).toNat)) (m.startLoop t cur) t.setup

def meter (p : Plan) (m : Machine) (a : Access := {}) : Option Machine × Cost :=
  executeMeter p a p.body p.first (m.afterGates p)

private theorem loopMeter_loop (p : Plan) (a : Access) (t : Traversal) (cur : Nat)
    (body : Machine → Option Machine × Cost) (k : Nat) (m : Machine) (c : Cost) :
    (loopMeter p a t cur body k m c).1 = loop p a t cur (fun u => (body u).1) k m := by
  induction k generalizing m c with
  | zero => rfl
  | succ k ih =>
    rw [loopMeter,loop]
    split
    · rfl
    cases m.advance p a t cur with
    | none => rfl
    | some pair =>
      obtain ⟨u,fee⟩ := pair
      simp only [bind,Option.bind_some]
      cases (body u).1 with
      | none => rfl
      | some v =>
        cases stop : v.stopped <;> simp [stop,ih]

theorem executeMeter_execute (p : Plan) (a : Access) (b : Code) (cur : Nat) (m : Machine) :
    (executeMeter p a b cur m).1 = execute p a b cur m := by
  induction b generalizing cur m with
  | skip | stop | set | emit | finish | update => rfl
  | seq x y hx hy =>
    simp only [executeMeter,chain,hx,hy,execute]
    cases h : execute p a x cur m <;> simp [h,hx]
    split <;> simp [hx,h]
  | branch e x y hx hy =>
    cases h : e.eval m.env with
    | none => simp [executeMeter,h,execute]
    | some v =>
      simp [executeMeter,execute,h]
      split <;> simp [hx,hy]
  | probe r i e y n hy hn =>
    simp only [executeMeter,execute,bind]
    cases e.eval m.env with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      split
      · cases (m.set cur k).load p a r cur with
        | none => rfl
        | some v => exact hy _ _
      · exact hn _ _
  | loop t b ih => simp [executeMeter,loopMeter_loop,ih,execute]

theorem meter_run (p : Plan) (m : Machine) (a : Access := {}) :
    (meter p m a).1 = run p m a := executeMeter_execute ..

end Lorenz.Plugin.Memory
