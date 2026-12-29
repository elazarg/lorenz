import Lorenz.Gpu.Validate

/-!
# From a submitted device binary to a metered Lorenz map

Decode the ELF file and its native instructions, then apply the lane
interpreter in any enumeration of the grid. Every store corresponds to
one source call at its actual debit. Masked lanes leave no traffic or
source charge. Register and memory allocations include entire waves.

The bounds below count logical data, source steps and simultaneous
allocation under the supplied profile. They make no timing claim.
-/
namespace Lorenz.Gpu

namespace Launch
variable {s : Shape} {h : Scalar.Helper} {x : Inputs s h} {events : List (Action s)}

def Action.vSteps (h : Scalar.Helper) : Action s → Nat
  | .idle => 0
  | .store _ args _ => (h.run args).2

def Action.slot : Action s → Option (Fin s.items)
  | .idle => none
  | .store i .. => some i

/-- Each store contributes four output bytes and at most one helper bill.
This works directly on the observed trace, regardless of its order. -/
theorem work_le (h : Scalar.Helper) (writes : (events.map Action.writeBytes).sum = s.writeBytes) :
    (events.map (Action.vSteps h)).sum ≤ s.items * h.cost := by
  have byStore (es : List (Action s)) :
      (es.map (Action.vSteps h)).sum * 4 ≤ (es.map Action.writeBytes).sum * h.cost := by
    induction es with
    | nil => simp
    | cons e _ ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      apply Nat.add_le_add _ ih
      cases e with
      | idle => simp [Action.vSteps,Action.writeBytes]
      | store _ args _ =>
        rw [Action.vSteps,Action.writeBytes,Nat.mul_comm 4]
        exact Nat.mul_le_mul_right 4 (h.paid args)
  have bound := byStore events
  rw [writes,Shape.writeBytes,Nat.mul_right_comm s.items] at bound
  exact Nat.le_of_mul_le_mul_right bound (by decide)

/-- Even in a reordered trace every output slot occurs exactly once. -/
theorem writes_once (p : events.Perm (trace x)) (i : Fin s.items) :
    (events.filterMap Action.slot).count i = 1 := by
  have mapped : List.ofFn (reference x) = (List.finRange s.items).map (reference x) := by
    rw [List.finRange,List.map_ofFn]
    rfl
  have slots : (trace x).filterMap Action.slot = List.finRange s.items := by
    rw [trace,mapped,List.filterMap_append,List.filterMap_map,
        List.filterMap_replicate_of_none (by rfl),List.append_nil]
    exact List.filterMap_some
  rw [(p.filterMap Action.slot).count_eq i,slots]
  exact (List.nodup_finRange s.items).count_of_mem (List.mem_finRange i)

/-- The per-store charge recovers the original metered call, including
input-dependent control flow and early exits. -/
theorem store_paid (p : events.Perm (trace x)) {i args w}
    (store : .store i args w ∈ events) :
    args = arguments x i ∧
    h.within args h.cost = some (w, (h.run args).2) ∧ w.toNat ≤ h.upper := by
  have mem := p.mem_iff.mp store
  rw [trace,List.mem_append] at mem
  rcases mem with real | idle
  · obtain ⟨k,eq⟩ := List.mem_ofFn.mp real
    obtain ⟨rfl,rfl,rfl⟩ := Action.store.inj eq
    exact ⟨rfl, by rw [h.within_spec, Scalar.limit, ite_eq_left (h.paid _)]; rfl,
      h.bounded _⟩
  · simp at idle

end Launch

namespace Native
open Launch

/-- Interpret the file itself. The function takes neither a certificate
nor an externally supplied register count or instruction stream. -/
def execute (bytes : ByteArray) {s : Shape} {h : Scalar.Helper} (x : Inputs s h)
    (lanes : List (Lane s)) : Option (List (Action s)) := do
  let image ← (Elf.decode bytes).toOption
  let code ← (Read.decode image.code).toOption
  lanes.mapM (code.step x)

/-- The supported gfx90a grammar has wave size 64, reads and writes global
arrays, and has no instructions that require private or group storage. -/
def Code.footprint (code : Code) : Kernel := ⟨64,code.vgprs,code.sgprs,0,0⟩

variable {j : Job} {p : Option Profile} {bytes : ByteArray}

theorem Certificate.footprint (r : Certificate j p bytes) : r.code.footprint = r.image.kernel := by
  obtain ⟨_,_,_,vg,sg,wave,group,priv,_⟩ := r.exact
  let k := r.image.kernel
  change Kernel.mk 64 r.code.vgprs r.code.sgprs 0 0 =
    Kernel.mk k.waveSize k.vgprs k.sgprs k.privateBytes k.groupBytes
  rw [Kernel.mk.injEq]
  exact ⟨wave.symm,vg,sg,priv.symm,group.symm⟩

theorem Certificate.reserved {profile : Profile} (r : Certificate j (some profile) bytes) :
    let n := j.resident.getD 1
    0 < n ∧ n ≤ j.shape.residency r.code.footprint profile ∧
    (j.shape.demand r.code.footprint profile n).Fits profile.capacity := by
  rw [r.footprint]
  have ok : j.shape.Feasible r.image.kernel profile (j.resident.getD 1) := r.fits
  exact ⟨r.required.1, r.required.2, ok.2.2.2.2.2⟩

/-- For an actual memory action, relate the address computed by the
machine to the effect's index in any supplied array. -/
theorem Certificate.store_address (r : Certificate j p bytes)
    {x : Inputs j.shape j.helper} {l : Lane j.shape} {i args w}
    (store : r.code.step x l = some (.store i args w)) (a : Region j.shape) :
    let ptr := address r.code.index a l
    ptr.toNat = a.base + i.val * 4 ∧ ptr.toNat % 4 = 0 ∧
    ptr.toNat + 4 ≤ a.base + j.shape.writeBytes := by
  rw [r.step x l,expected] at store
  split at store
  · rename_i live
    obtain ⟨rfl,_,_⟩ := Action.store.inj (Option.some.inj store)
    exact r.address_ok a l live
  · simp at store


/-- The resource claim is indexed by the original file, job and actual
trace. Exact read and write totals also hold for jobs that omit a cap. -/
structure Accounted (j : Job) (p : Option Profile) (bytes : ByteArray)
    (x : Inputs j.shape j.helper) (lanes : List (Lane j.shape))
    (events : List (Action j.shape)) : Prop where
  ran : execute bytes x lanes = some events
  effects : events.Perm (trace x)
  once : ∀ i, (events.filterMap Action.slot).count i = 1
  paid : ∀ {i args w}, .store i args w ∈ events →
    args = arguments x i ∧
    j.helper.within args j.helper.cost = some (w, (j.helper.run args).2) ∧
    w.toNat ≤ j.helper.upper
  reads : (events.map Action.readBytes).sum = j.shape.readBytes j.helper.params.length
  writes : (events.map Action.writeBytes).sum = j.shape.writeBytes
  work : (events.map (Action.vSteps j.helper)).sum ≤ j.shape.items * j.helper.cost
  readCap : Within j.payload.readBytes (events.map Action.readBytes).sum
  writeCap : Within j.payload.writeBytes (events.map Action.writeBytes).sum
  stepCap : Within j.payload.steps (events.map (Action.vSteps j.helper)).sum
  device : ∃ (im : Elf.Image) (code : Code),
    Elf.decode bytes = .ok im ∧ Read.decode im.code = .ok code ∧
    im.Linked bytes ∧ im.Reported bytes ∧ code.Compatible im ∧
    (∀ cap ∈ j.caps, im.metric cap.1 ≤ cap.2) ∧ j.allocation code.footprint p

/-- Every certified file implements the complete map under the specified
traffic, source work, native resource and residency constraints. -/
theorem Certificate.end_to_end (r : Certificate j p bytes) (x : Inputs j.shape j.helper)
    {lanes : List (Lane j.shape)} (order : lanes.Perm (grid j.launchable.1)) :
    ∃ events, Accounted j p bytes x lanes events := by
  obtain ⟨events,ran,effects,reads,writes⟩ := r.full_trace x order
  have work := work_le j.helper writes
  refine ⟨events, ?_, effects, writes_once effects, fun store => store_paid effects store,
    reads, writes, work, reads.symm ▸ j.within.1, writes.symm ▸ j.within.2.1, ?_,
    r.image,r.code,r.read,r.decoded,r.linked.1,r.linked.2,r.exact,r.caps,?_⟩
  · simp only [execute,r.read,Except.toOption,r.decoded,bind,Option.bind_some,ran]
  · have cap := j.within.2.2
    cases e : j.payload.steps with
    | none => exact Nat.le_refl _
    | some n =>
      rw [e] at cap
      exact Nat.le_trans work cap
  · rw [r.footprint]
    exact r.fits

end Native
end Lorenz.Gpu
