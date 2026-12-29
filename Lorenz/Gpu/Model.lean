import Std

/-!
# Resources for a one-dimensional GPU map

A launch has two sizes. `items` counts actual calls, while `lanes`
counts the fully populated workgroups dispatched by the host. Within
each group the resource model allocates complete waves, including
inactive lanes. Vector registers and private bytes are charged per lane,
scalar registers per wave and shared memory once per workgroup.

A profile describes an abstract pool of resources with explicit rounding
rules. Its exact simultaneous capacity says nothing about the order,
placement or timing chosen by a physical scheduler.
-/
namespace Lorenz.Gpu

def divUp (n d : Nat) : Nat := (n + d - 1) / d

/-- Allocate the smallest whole number of units that covers `n`. -/
def roundUp (n unit : Nat) : Nat := divUp n unit * unit

theorem divUp_le_iff {n d count : Nat} (pos : 0 < d) :
    divUp n d ≤ count ↔ n ≤ count * d := by
  rw [divUp,Nat.div_le_iff_le_mul pos]
  omega

theorem roundUp_covers {n d : Nat} (pos : 0 < d) : n ≤ roundUp n d :=
  (divUp_le_iff pos).mp (Nat.le_refl _)

theorem roundUp_lt {n d : Nat} (pos : 0 < d) : roundUp n d < n + d :=
  Nat.lt_of_le_of_lt (Nat.div_mul_le_self (n+d-1) d) (by omega)

theorem roundUp_mono {m n d : Nat} (le : m ≤ n) (pos : 0 < d) :
    roundUp m d ≤ roundUp n d :=
  Nat.mul_le_mul_right _ ((divUp_le_iff pos).mpr (Nat.le_trans le (roundUp_covers pos)))

structure Shape where
  items : Nat
  threads : Nat
  deriving Repr, DecidableEq

namespace Shape

def Valid (s : Shape) : Prop :=
  0 < s.items ∧ s.items < 2^32 ∧ 0 < s.threads ∧ s.threads ≤ 1024

instance (s : Shape) : Decidable s.Valid := by unfold Valid; infer_instance

def groups (s : Shape) := divUp s.items s.threads
def lanes (s : Shape) := s.groups * s.threads

/-- The grid field counts all dispatched work-items, including the tail. -/
def Launchable (s : Shape) : Prop := s.Valid ∧ s.lanes < 2^32

instance (s : Shape) : Decidable s.Launchable := by unfold Launchable; infer_instance

/-- Number of complete waves needed by one workgroup. -/
def waves (s : Shape) (waveSize : Nat) := divUp s.threads waveSize

/-- Logical payload, independent of cache behavior and coalescing. -/
def readBytes (s : Shape) (arity : Nat) := s.items * (arity * 4)
def writeBytes (s : Shape) := s.items * 4

end Shape

/-- Requirements before allocation rounding. All bytes are fixed storage.
A caller must include any extra dynamic storage before testing feasibility. -/
structure Kernel where
  waveSize : Nat
  vgprs : Nat
  sgprs : Nat
  privateBytes : Nat
  groupBytes : Nat
  deriving Repr, DecidableEq

def Kernel.Fits (k limit : Kernel) : Prop :=
  k.waveSize = limit.waveSize ∧ k.vgprs ≤ limit.vgprs ∧ k.sgprs ≤ limit.sgprs ∧
  k.privateBytes ≤ limit.privateBytes ∧ k.groupBytes ≤ limit.groupBytes

instance (k limit : Kernel) : Decidable (k.Fits limit) := by unfold Kernel.Fits; infer_instance

def Kernel.describe (k : Kernel) : String :=
  s!"wave={k.waveSize} vgprs={k.vgprs} sgprs={k.sgprs} " ++
  s!"private_bytes={k.privateBytes} group_bytes={k.groupBytes}"

/-- Aggregate counts in a single resource pool. Registers are counted in
32-bit slots, after scaling by the number of lanes or waves. -/
structure Capacity where
  groups : Nat
  waves : Nat
  vgprs : Nat
  sgprs : Nat
  privateBytes : Nat
  groupBytes : Nat
  deriving Repr, DecidableEq

namespace Capacity

def Fits (need limit : Capacity) : Prop :=
  need.groups ≤ limit.groups ∧ need.waves ≤ limit.waves ∧
  need.vgprs ≤ limit.vgprs ∧ need.sgprs ≤ limit.sgprs ∧
  need.privateBytes ≤ limit.privateBytes ∧ need.groupBytes ≤ limit.groupBytes

instance (a b : Capacity) : Decidable (a.Fits b) := by unfold Fits; infer_instance

def describe (c : Capacity) : String :=
  s!"groups={c.groups} waves={c.waves} vgpr_slots={c.vgprs} sgpr_slots={c.sgprs} " ++
  s!"private_bytes={c.privateBytes} group_bytes={c.groupBytes}"

def scale (c : Capacity) (n : Nat) : Capacity :=
  ⟨n*c.groups, n*c.waves, n*c.vgprs, n*c.sgprs, n*c.privateBytes, n*c.groupBytes⟩

theorem Fits.refl (c : Capacity) : c.Fits c := by simp [Fits]

theorem Fits.trans {a b c : Capacity} (ab : a.Fits b) (bc : b.Fits c) : a.Fits c := by
  unfold Fits at *
  omega

theorem Fits.scale {a b : Capacity} (ab : a.Fits b) (n : Nat) :
    (a.scale n).Fits (b.scale n) := by
  unfold Fits at ab
  simpa only [Fits, Capacity.scale] using
    And.intro (Nat.mul_le_mul_left n ab.1)
      ⟨Nat.mul_le_mul_left n ab.2.1, Nat.mul_le_mul_left n ab.2.2.1,
       Nat.mul_le_mul_left n ab.2.2.2.1, Nat.mul_le_mul_left n ab.2.2.2.2.1,
       Nat.mul_le_mul_left n ab.2.2.2.2.2⟩

/-- A zero demand on an axis leaves the previous upper bound unchanged. -/
private def clamp (available perGroup prior : Nat) : Nat :=
  if perGroup = 0 then prior else min prior (available / perGroup)

private theorem le_clamp_iff {available perGroup prior n : Nat} :
    n ≤ clamp available perGroup prior ↔ n ≤ prior ∧ n * perGroup ≤ available := by
  unfold clamp
  split
  · simp_all
  · rename_i ne
    rw [Nat.le_min, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ne)]

/-- Apply each cap once, regardless of its numeric size. -/
def copies (need limit : Capacity) (available : Nat) : Nat :=
  let n := clamp limit.groups need.groups available
  let n := clamp limit.waves need.waves n
  let n := clamp limit.vgprs need.vgprs n
  let n := clamp limit.sgprs need.sgprs n
  let n := clamp limit.privateBytes need.privateBytes n
  clamp limit.groupBytes need.groupBytes n

theorem le_copies_iff {need limit : Capacity} {available n : Nat} :
    n ≤ need.copies limit available ↔ n ≤ available ∧ (need.scale n).Fits limit := by
  simp only [copies, le_clamp_iff, scale, Fits, and_assoc]

end Capacity

/-- Vector and private granules apply to each lane, scalar granules to
each wave and group granules to the entire workgroup. -/
structure Profile where
  vgprGranule : Nat
  sgprGranule : Nat
  groupGranule : Nat
  privateGranule : Nat
  capacity : Capacity
  deriving Repr, DecidableEq

def Profile.Valid (p : Profile) : Prop :=
  0 < p.vgprGranule ∧ 0 < p.sgprGranule ∧ 0 < p.groupGranule ∧ 0 < p.privateGranule

instance (p : Profile) : Decidable p.Valid := by unfold Profile.Valid; infer_instance

namespace Shape

def perGroup (s : Shape) (k : Kernel) (p : Profile) : Capacity :=
  let w := s.waves k.waveSize
  let slots := w * k.waveSize
  ⟨1, w, slots * roundUp k.vgprs p.vgprGranule, w * roundUp k.sgprs p.sgprGranule,
   slots * roundUp k.privateBytes p.privateGranule, roundUp k.groupBytes p.groupGranule⟩

def demand (s : Shape) (k : Kernel) (p : Profile) (resident : Nat) :=
  (s.perGroup k p).scale resident

def Feasible (s : Shape) (k : Kernel) (p : Profile) (resident : Nat) : Prop :=
  s.Launchable ∧ 0 < k.waveSize ∧ p.Valid ∧ 0 < resident ∧ resident ≤ s.groups ∧
  (s.demand k p resident).Fits p.capacity

instance (s : Shape) (k : Kernel) (p : Profile) (n : Nat) :
    Decidable (s.Feasible k p n) := by unfold Feasible; infer_instance

/-- Greatest feasible number of simultaneous groups, or zero if the
launch or the profile is invalid or a single group cannot fit. -/
def residency (s : Shape) (k : Kernel) (p : Profile) : Nat :=
  if s.Launchable ∧ 0 < k.waveSize ∧ p.Valid then (s.perGroup k p).copies p.capacity s.groups
  else 0

variable {s : Shape} {k l : Kernel} {p : Profile} {n : Nat}

theorem feasible_iff : s.Feasible k p n ↔ 0 < n ∧ n ≤ s.residency k p := by
  unfold Feasible residency
  split
  · rename_i ok
    rw [Capacity.le_copies_iff]
    simp only [ok.1, ok.2.1, ok.2.2, demand, true_and]
  · rename_i invalid
    constructor
    · rintro ⟨a,b,c,_⟩
      exact (invalid ⟨a,b,c⟩).elim
    · omega

theorem residency_maximal (ok : s.Feasible k p n) : n ≤ s.residency k p :=
  (feasible_iff.mp ok).2

theorem residency_fits (pos : 0 < s.residency k p) : s.Feasible k p (s.residency k p) :=
  feasible_iff.mpr ⟨pos,Nat.le_refl _⟩

theorem demand_mono (fits : k.Fits l) (good : p.Valid) :
    (s.demand k p n).Fits (s.demand l p n) := by
  apply Capacity.Fits.scale
  simp only [perGroup,Capacity.Fits,fits.1]
  exact ⟨Nat.le_refl _, Nat.le_refl _,
    Nat.mul_le_mul_left _ (roundUp_mono fits.2.1 good.1),
    Nat.mul_le_mul_left _ (roundUp_mono fits.2.2.1 good.2.1),
    Nat.mul_le_mul_left _ (roundUp_mono fits.2.2.2.1 good.2.2.2),
    roundUp_mono fits.2.2.2.2 good.2.2.1⟩

/-- A profile that accepts an upper bound also accepts a replacement with
the same wave size and no increase in any resource. -/
theorem Feasible.weaken (ok : s.Feasible l p n) (fits : k.Fits l) : s.Feasible k p n := by
  obtain ⟨launch,wave,valid,pos,le,bill⟩ := ok
  exact ⟨launch, fits.1.symm ▸ wave, valid, pos, le, (demand_mono fits valid).trans bill⟩

theorem residency_mono (fits : k.Fits l) : s.residency l p ≤ s.residency k p := by
  by_cases pos : 0 < s.residency l p
  · exact residency_maximal ((residency_fits pos).weaken fits)
  · omega

end Shape

end Lorenz.Gpu
