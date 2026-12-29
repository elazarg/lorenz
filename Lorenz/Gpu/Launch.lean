import Lorenz.Gpu.Model
import Lorenz.Wasm.WordCheck

/-!
# A map launch over a certified word function

Each active lane reads one word per argument and writes one result.
`Launch.run` lists effects in increasing grid index for accounting.
No timing or scheduling order is assumed. Read-only inputs occupy
regions disjoint from the output, and different lanes write disjoint words.

The scalar execution in this model is the certified WebAssembly function.
Relating another backend's device instructions to that function is a
separate validation obligation.
-/
namespace Lorenz.Gpu

theorem Shape.covered {s : Shape} (ok : s.Valid) : s.items ≤ s.lanes :=
  roundUp_covers ok.2.2.1

theorem Shape.padding {s : Shape} (ok : s.Valid) : s.lanes - s.items < s.threads := by
  have : s.lanes < s.items + s.threads := roundUp_lt ok.2.2.1
  have := ok.2.2.1
  omega

/-- Physical coordinates. The last workgroup can contain inactive lanes. -/
structure Lane (s : Shape) where
  group : Fin s.groups
  thread : Fin s.threads
  deriving DecidableEq, Repr

namespace Lane

variable {s : Shape}

def index (l : Lane s) := l.group.val * s.threads + l.thread.val

theorem in_grid (l : Lane s) : l.index < s.lanes := by
  have h := Nat.mul_le_mul_right s.threads l.group.isLt
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.thread.isLt _) h

def atIndex (ok : s.Valid) (j : Fin s.lanes) : Lane s :=
  ⟨⟨j.val / s.threads, (Nat.div_lt_iff_lt_mul ok.2.2.1).mpr j.isLt⟩,
   ⟨j.val % s.threads, Nat.mod_lt _ ok.2.2.1⟩⟩

theorem index_at (ok : s.Valid) (j : Fin s.lanes) : (atIndex ok j).index = j.val := by
  rw [index,atIndex,Nat.mul_comm]
  exact Nat.div_add_mod ..

theorem at_index (ok : s.Valid) (l : Lane s) : atIndex ok ⟨l.index,l.in_grid⟩ = l := by
  cases l with
  | mk g t =>
    simp only [index,atIndex,Lane.mk.injEq,Fin.ext_iff]
    rw [Nat.mul_comm]
    exact (Nat.div_mod_unique ok.2.2.1).mpr ⟨Nat.add_comm .., t.isLt⟩

theorem unique (ok : s.Valid) {l r : Lane s} (eq : l.index = r.index) : l = r := by
  have same : (⟨l.index,l.in_grid⟩ : Fin s.lanes) = ⟨r.index,r.in_grid⟩ := Fin.ext eq
  exact (at_index ok l).symm.trans ((congrArg (atIndex ok) same).trans (at_index ok r))

/-- Compute the index with the width used by the grid ABI. -/
def rawIndex (l : Lane s) : BitVec 32 :=
  BitVec.ofNat 32 l.group.val * BitVec.ofNat 32 s.threads + BitVec.ofNat 32 l.thread.val

theorem rawIndex_exact (ok : s.Launchable) (l : Lane s) : l.rawIndex.toNat = l.index := by
  have group : l.group.val < 2^32 := by
    have m := Nat.mul_le_mul_left l.group.val ok.1.2.2.1
    rw [Nat.mul_one] at m
    have := Nat.lt_trans l.in_grid ok.2
    unfold index at this
    omega
  have width : s.threads < 2^32 := by have := ok.1.2.2.2; omega
  have thread := Nat.lt_trans l.thread.isLt width
  have all := Nat.lt_trans l.in_grid ok.2
  unfold index at all
  have base : l.group.val * s.threads < 2^32 := by omega
  simp only [rawIndex, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt group, Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt thread,
    Nat.mod_eq_of_lt base, Nat.mod_eq_of_lt all, index]

end Lane

/-- The host supplies one aligned region of four bytes per item, including
an address-space bound on its exclusive end. -/
structure Region (s : Shape) where
  base : Nat
  aligned : base % 4 = 0
  fits : base + s.writeBytes ≤ 2^64

namespace Region

variable {s : Shape}

def Disjoint (a b : Region s) : Prop :=
  a.base + s.writeBytes ≤ b.base ∨ b.base + s.writeBytes ≤ a.base

def address (r : Region s) (l : Lane s) : BitVec 64 :=
  BitVec.ofNat 64 r.base + l.rawIndex.setWidth 64 * 4

theorem access (r : Region s) (l : Lane s) (ok : s.Launchable) (active : l.index < s.items) :
    (r.address l).toNat = r.base + l.index * 4 ∧
    (r.address l).toNat % 4 = 0 ∧
    (r.address l).toNat + 4 ≤ r.base + s.writeBytes := by
  have fit := r.fits
  unfold Shape.writeBytes at fit
  have bound : r.base + l.index * 4 < 2^64 := by omega
  have off : l.index * 4 < 2^64 := by omega
  have exactAddress : (r.address l).toNat = r.base + l.index * 4 := by
    rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_mul,BitVec.toNat_setWidth,
        l.rawIndex_exact ok]
    change (r.base % 2^64 + (l.index % 2^64 * 4) % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show r.base < 2^64 by omega),
        Nat.mod_eq_of_lt (show l.index < 2^64 by omega), Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt bound]
  rw [exactAddress, Nat.add_mul_mod_self_right, r.aligned, Shape.writeBytes]
  omega

theorem separate_writes (r : Region s) (l m : Lane s) (ok : s.Launchable)
    (active : l.index < s.items) (active' : m.index < s.items) (distinct : l ≠ m) :
    (r.address l).toNat + 4 ≤ (r.address m).toNat ∨
    (r.address m).toNat + 4 ≤ (r.address l).toNat := by
  rw [(r.access l ok active).1, (r.access m ok active').1]
  have ne : l.index ≠ m.index := fun h => distinct (Lane.unique ok.1 h)
  omega

theorem separate_accesses {a b : Region s} (apart : a.Disjoint b) (l m : Lane s)
    (ok : s.Launchable) (active : l.index < s.items) (active' : m.index < s.items) :
    (a.address l).toNat + 4 ≤ (b.address m).toNat ∨
    (b.address m).toNat + 4 ≤ (a.address l).toNat := by
  obtain ⟨e,_,le⟩ := a.access l ok active
  obtain ⟨e',_,le'⟩ := b.access m ok active'
  unfold Disjoint at apart
  omega

end Region

namespace Launch

/-- One source array per parameter and a distinct output array. -/
structure Layout (s : Shape) (h : Scalar.Helper) where
  input : Fin h.params.length → Region s
  output : Region s
  disjoint : ∀ j, output.Disjoint (input j)

structure Inputs (s : Shape) (h : Scalar.Helper) where
  read : Fin h.params.length → Fin s.items → Scalar.Word

inductive Action (s : Shape) where
  | idle
  | store (index : Fin s.items) (reads : List Scalar.Word) (value : Scalar.Word)
  deriving Repr, DecidableEq

variable {s : Shape} {h : Scalar.Helper} {bytes : ByteArray} {limit : Wasm.Bill}

def arguments (x : Inputs s h) (i : Fin s.items) :=
  List.ofFn fun j => x.read j i

theorem arity (x : Inputs s h) (i : Fin s.items) :
    (arguments x i).length = h.params.length := List.length_ofFn

def reference (x : Inputs s h) (i : Fin s.items) : Action s :=
  .store i (arguments x i) (h.eval (arguments x i))

def expected (x : Inputs s h) (l : Lane s) : Action s :=
  if active : l.index < s.items then reference x ⟨l.index,active⟩ else .idle

/-- Inactive lanes perform no reads. Failure (`none`) is distinct from a
successful inactive lane (`some .idle`). -/
def step (bytes : ByteArray) (limit : Wasm.Bill) (x : Inputs s h) (l : Lane s) :
    Option (Action s) := do
  if active : l.rawIndex.toNat < s.items then
    let i : Fin s.items := ⟨l.rawIndex.toNat,active⟩
    let args := arguments x i
    let (w,_) ← Wasm.execute bytes (Scalar.values args) limit
    return .store i args w
  else return .idle

theorem correct (x : Inputs s h) (l : Lane s) (ok : s.Launchable)
    (c : Wasm.Certificate (Wasm.Kernel.spec h) bytes) (funded : c.bill.Fits limit) :
    step bytes limit x l = some (expected x l) := by
  simp only [step, expected, l.rawIndex_exact ok]
  split
  · rename_i active
    let i : Fin s.items := ⟨l.index,active⟩
    let args := arguments x i
    obtain ⟨w,left,exec,_,_,_,_,result⟩ := c.run (Scalar.values args) limit funded
    rw [← result args rfl] at exec
    rw [exec]
    rfl
  · rfl

theorem one_writer (x : Inputs s h) (ok : s.Launchable)
    (c : Wasm.Certificate (Wasm.Kernel.spec h) bytes) (funded : c.bill.Fits limit)
    (i : Fin s.items) :
    ∃ l : Lane s, step bytes limit x l = some (reference x i) ∧
      ∀ m args value, step bytes limit x m = some (.store i args value) → m = l := by
  let j : Fin s.lanes := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Shape.covered ok.1)⟩
  refine ⟨Lane.atIndex ok.1 j,?_,?_⟩
  · rw [correct x _ ok c funded]
    simp only [expected,Lane.index_at, j, i.isLt,dite_eq_left]
  · intro m args value e
    rw [correct x _ ok c funded,expected] at e
    apply Lane.unique ok.1
    rw [Lane.index_at]
    split at e
    · exact congrArg Fin.val (Action.store.inj (Option.some.inj e)).1
    · simp at e

/-- Each store has the source debit and the additional range recovered
from the target. The source budget is per active lane. -/
theorem paid (x : Inputs s h) (ok : s.Launchable)
    (c : Wasm.Certificate (Wasm.Kernel.spec h) bytes) (funded : c.bill.Fits limit)
    {l : Lane s} {i : Fin s.items} {args : List Scalar.Word} {w : Scalar.Word}
    (store : step bytes limit x l = some (.store i args w)) :
    h.within args h.cost = some (w,(h.run args).2) ∧
    w.toNat ≤ (Wasm.Kernel.feedback c).val := by
  rw [correct x _ ok c funded,expected] at store
  split at store
  · obtain ⟨_,rfl,rfl⟩ := Action.store.inj (Option.some.inj store)
    exact ⟨by rw [h.within_spec, Scalar.limit, ite_eq_left (h.paid _)]; rfl,
      (Wasm.Kernel.feedback c).property _⟩
  · simp at store

theorem Layout.read_stable (layout : Layout s h) (ok : s.Launchable)
    {l m : Lane s} (live : l.index < s.items) (live' : m.index < s.items)
    (j : Fin h.params.length) :
    (layout.output.address l).toNat + 4 ≤ ((layout.input j).address m).toNat ∨
    ((layout.input j).address m).toNat + 4 ≤ (layout.output.address l).toNat :=
  Region.separate_accesses (layout.disjoint j) l m ok live live'

def grid (ok : s.Valid) : List (Lane s) := List.ofFn (Lane.atIndex ok)

theorem grid_mem (ok : s.Valid) (l : Lane s) : l ∈ grid ok :=
  List.mem_ofFn.mpr ⟨_,Lane.at_index ok l⟩

theorem grid_nodup (ok : s.Valid) : (grid ok).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ lt eq
  have e := congrArg Lane.index eq
  simp only [grid,List.getElem_ofFn,Lane.index_at] at e
  omega

/-- An accounting semantics. Logical effects can be enumerated in any
order. The resource checker uses closed formulas instead of enumerating. -/
def run (bytes : ByteArray) (limit : Wasm.Bill) (x : Inputs s h) (lanes : List (Lane s)) :=
  lanes.mapM (step bytes limit x)

def trace (x : Inputs s h) : List (Action s) :=
  List.ofFn (reference x) ++ List.replicate (s.lanes - s.items) .idle

private theorem grid_trace (ok : s.Valid) (x : Inputs s h) :
    (grid ok).map (expected x) = trace x := by
  rw [grid,List.map_ofFn,trace]
  apply List.ext_getElem
  · simp only [List.length_append,List.length_replicate,List.length_ofFn]
    have := Shape.covered ok
    omega
  · intro i _ _
    rw [List.getElem_ofFn]
    simp only [Function.comp_apply,expected,Lane.index_at]
    by_cases live : i < s.items
    · rw [List.getElem_append_left (by simpa using live),List.getElem_ofFn,dite_eq_left live]
    · rw [List.getElem_append_right (by simp; omega),List.getElem_replicate,dite_eq_right live]

def Action.readBytes : Action s → Nat
  | .idle => 0
  | .store _ xs _ => xs.length * 4

def Action.writeBytes : Action s → Nat
  | .idle => 0
  | .store .. => 4

private theorem sum_perm {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem payload {x : Inputs s h} {events : List (Action s)} (p : events.Perm (trace x))
    (cost : Action s → Nat) (n : Nat) (idle : cost .idle = 0)
    (unit : ∀ i, cost (reference x i) = n) :
    (events.map cost).sum = s.items * n := by
  have same : (List.ofFn (reference x)).map cost = List.replicate s.items n := by
    rw [List.map_ofFn,List.eq_replicate_iff]
    refine ⟨List.length_ofFn,?_⟩
    intro a mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact unit i
  rw [sum_perm (p.map cost),trace,List.map_append,same,List.map_replicate,idle,
      List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat]
  simp

/-- Any target matching the expected action at every physical lane
implements a complete map in every permutation of the grid. -/
theorem map_trace (x : Inputs s h) (ok : s.Valid)
    (action : Lane s → Option (Action s)) (agrees : ∀ l, action l = some (expected x l))
    {lanes : List (Lane s)} (order : lanes.Perm (grid ok)) :
    ∃ events, lanes.mapM action = some events ∧
      events.Perm (trace x) ∧
      (events.map Action.readBytes).sum = s.readBytes h.params.length ∧
      (events.map Action.writeBytes).sum = s.writeBytes := by
  have steps : action = fun l => pure (expected x l) := funext agrees
  have emitted := order.map (expected x)
  rw [grid_trace] at emitted
  rw [steps,List.mapM_pure]
  exact ⟨_, rfl, emitted,
    payload emitted _ _ rfl (fun i => by simp only [reference,Action.readBytes,arity]),
    payload emitted _ _ rfl (fun _ => rfl)⟩

/-- All effects agree with the map in every enumeration of the physical
grid. Tail lanes contribute no arguments and no output. -/
theorem full_trace (x : Inputs s h) (ok : s.Launchable)
    (c : Wasm.Certificate (Wasm.Kernel.spec h) bytes) (funded : c.bill.Fits limit)
    {lanes : List (Lane s)} (order : lanes.Perm (grid ok.1)) :
    ∃ events, run bytes limit x lanes = some events ∧
      events.Perm (trace x) ∧
      (events.map Action.readBytes).sum = s.readBytes h.params.length ∧
      (events.map Action.writeBytes).sum = s.writeBytes :=
  map_trace x ok.1 _ (fun l => correct x l ok c funded) order

end Launch

end Lorenz.Gpu
