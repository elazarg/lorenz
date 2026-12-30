import Lorenz.Plugin.Plan
import Lorenz.Plugin.Meter

/-!
# A pass over disjoint inputs in linear memory

Run the emitted statement macros against a flat array of aligned words.
Loads use the selected reader's base and a cursor local. A probe saves
its index in the next available cursor and checks the unsigned bound
before computing an address. Stores use the scratch base and emission
count. Scalar operations use the WebAssembly expression semantics.

The same execution succeeds with a watch on every load and store. The
watch permits reads from initialized input and stores up to the largest
scratch prefix reached. Rolling back a segment reduces the visible
length. Its earlier stores still count toward the required space.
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

/-- A dense reader pair leaves a full stride after the first input,
even when only a short prefix of that region is initialized. -/
theorem staged_pair {p : Plan} {xs ys : List Word} {mem : Words} {stride : Nat}
    (count : p.readers = 2) (limit : p.limit = stride) (layout : p.placement = .dense)
    (left : Contains mem 0 xs) (right : Contains mem stride ys) :
    Staged p mem [xs,ys] := by
  intro i hi
  rw [count] at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simpa [Plan.base, layout, Stream.readAt] using left
  · simpa [Plan.base, layout, Stream.readAt, limit] using right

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

def regions (p : Plan) (ns : List Nat) (high : Nat) : Access :=
  ⟨fun i => (List.range p.readers).any fun r =>
      decide (p.base r ≤ i ∧ i < p.base r + ns[r]?.getD 0),
   fun i => decide (p.scratch ≤ i ∧ i < p.scratch + high)⟩

/-- Padding between initialized reader prefixes is outside the load mask. -/
theorem regions_load_iff (p : Plan) (ns : List Nat) (high i : Nat) :
    (regions p ns high).load i = true ↔
      ∃ r, r < p.readers ∧ p.base r ≤ i ∧ i < p.base r + ns[r]?.getD 0 := by
  simp [regions, List.any_eq_true]

/-- Access masks may impose arbitrary additional restrictions outside
the initialized inputs and the used scratch prefix. -/
def Access.Covers (a : Access) (p : Plan) (ns : List Nat) (high : Nat) : Prop :=
  (∀ r, r < p.readers → ∀ i, i < ns[r]?.getD 0 → a.load (p.base r + i) = true) ∧
  (∀ j, j < high → a.store (p.scratch + j) = true)

theorem regions_cover (p : Plan) (ns : List Nat) (high : Nat) :
    (regions p ns high).Covers p ns high := by
  constructor
  · intro r hr i hi
    exact (regions_load_iff ..).mpr ⟨r,hr,Nat.le_add_right ..,Nat.add_lt_add_left hi _⟩
  · intro j hj
    exact decide_eq_true ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩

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

def Machine.load (m : Machine) (p : Plan) (a : Access) (r cur : Nat) : Option Word := do
  let i ← index p.pages (p.base r) (m.env cur)
  if a.load i then some (m.mem i) else none

def Machine.emit (m : Machine) (p : Plan) (a : Access) (v : Word) : Option Machine := do
  let i ← index p.pages p.scratch (m.env p.slots)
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

/-- A normal last visit reaches the final test. A break bypasses the
back edge and that test. The extra counter fails if the cursor overruns. -/
def loop (p : Plan) (a : Access) (r cur dst : Nat) (body : Machine → Option Machine) :
    Nat → Machine → Option Machine
  | 0, m => if (m.env cur).toNat ≥ (m.env (lenSlot r)).toNat then some m else none
  | k+1, m => do
    if (m.env cur).toNat ≥ (m.env (lenSlot r)).toNat then return m
    let v ← m.load p a r cur
    let t ← body (m.set dst v)
    if t.stopped then return {t with stopped := false}
    loop p a r cur dst body k (t.inc cur)

def execute (p : Plan) (a : Access) : Code → Nat → Machine → Option Machine
  | .skip, _, m => some m
  | .stop, _, m => some {m with stopped := true}
  | .set i e, _, m => (e.eval m.env).map (m.set i)
  | .emit e, _, m => (e.eval m.env).bind (m.emit p a)
  | .finish e, _, m => (e.eval m.env).map (m.settle p)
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
  | .scan r i b, cur, m =>
    loop p a r cur i (execute p a b (cur+1)) (m.env (lenSlot r)).toNat (m.set cur 0)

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

/-- Constant, set, block, loop. -/
def startScan : Cost := ⟨4,1,2⟩

/-- Two gets, unsigned comparison, conditional exit. -/
def test (c : Cost) := appendCost c ⟨4,2,2⟩

/-- Address, load and set precede the body. The two scan labels
remain live until the last test. An increment and branch come last. -/
def throughBody (c b : Cost) :=
  let read := appendCost (test c) ⟨5,2,2⟩
  appendCost read {b with control := b.control + 2}

def visit (c b : Cost) := appendCost (throughBody c b) ⟨5,2,2⟩

/-- Compute the byte address, leave it below the scalar expression,
then store the result and increment the count. -/
def storeCost (e : Cost) :=
  appendCost (appendCost ⟨3,2,0⟩ {e with stack := 1 + e.stack}) ⟨5,2,0⟩

def loopMeter (p : Plan) (a : Access) (r cur dst : Nat)
    (body : Machine → Option Machine × Cost) : Nat → Machine → Cost → Option Machine × Cost
  | 0, m, c => (if (m.env cur).toNat ≥ (m.env (lenSlot r)).toNat then some m else none, test c)
  | k+1, m, c =>
    if (m.env cur).toNat ≥ (m.env (lenSlot r)).toNat then (some m,test c)
    else
      match m.load p a r cur with
      | none => (none,test c)
      | some v =>
        let b := body (m.set dst v)
        match b.1 with
        | none => (none,b.2)
        | some t =>
          if t.stopped then (some {t with stopped := false}, throughBody c b.2)
          else loopMeter p a r cur dst body k (t.inc cur) (visit c b.2)

def executeMeter (p : Plan) (a : Access) : Code → Nat → Machine → Option Machine × Cost
  | .skip, _, m => (some m,zero)
  | .stop, _, m => (some {m with stopped := true},⟨1,0,0⟩)
  | .set i e, cur, m => (execute p a (.set i e) cur m,(e.spent m.env).unary)
  | .emit e, cur, m => (execute p a (.emit e) cur m,storeCost (e.spent m.env))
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
  | .scan r i b, cur, m =>
    loopMeter p a r cur i (executeMeter p a b (cur+1)) (m.env (lenSlot r)).toNat (m.set cur 0) startScan

def meter (p : Plan) (m : Machine) (a : Access := {}) : Option Machine × Cost :=
  executeMeter p a p.body p.first (m.afterGates p)

private theorem loopMeter_loop (p : Plan) (a : Access) (r cur dst : Nat)
    (body : Machine → Option Machine × Cost) (k : Nat) (m : Machine) (c : Cost) :
    (loopMeter p a r cur dst body k m c).1 = loop p a r cur dst (fun t => (body t).1) k m := by
  induction k generalizing m c with
  | zero => rfl
  | succ k ih =>
    rw [loopMeter,loop]
    split
    · rfl
    cases h : m.load p a r cur with
    | none => rfl
    | some v =>
      simp only [bind,Option.bind_some]
      cases hr : (body (m.set dst v)).1 with
      | none => rfl
      | some t =>
        cases ht : t.stopped <;> simp [ht,ih]

theorem executeMeter_execute (p : Plan) (a : Access) (b : Code) (cur : Nat) (m : Machine) :
    (executeMeter p a b cur m).1 = execute p a b cur m := by
  induction b generalizing cur m with
  | skip | stop | set | emit | finish => rfl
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
  | scan r i b ih => simp [executeMeter,loopMeter_loop,ih,execute]

theorem meter_run (p : Plan) (m : Machine) (a : Access := {}) :
    (meter p m a).1 = run p m a := executeMeter_execute ..

end Lorenz.Plugin.Memory
