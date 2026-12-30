import Lorenz.Owner.Carry

/-!
# Change the resident owners between calls

Kept and discarded owners are described by their capacities, including
unused space. Fresh inputs are dense. The host releases every discarded
owner before staging any new one, then resumes with all final owners live.
-/
namespace Lorenz.Owner
open Store Static

structure Handoff where
  keep : List Nat
  drop : List Nat
  fresh : List Nat
  deriving Repr, DecidableEq

namespace Handoff

def cells (capacities : List Nat) := (capacities.map (· + 1)).sum

private def sequence (op : Nat → Usage) (ns : List Nat) : Usage :=
  ns.foldr (fun n rest => (op n).seq rest) .zero

variable (h : Handoff)

def initial := cells h.keep + cells h.drop
def final := cells h.keep + cells h.fresh
def peak := max h.initial h.final
def steps := h.drop.length + (h.fresh.map (· + 3)).sum

/-- These are the only new actions after a previous receipt.
Each dense input uses the prepaid write justified by `Owner.stage_eq`. -/
def changes : Usage :=
  (sequence (fun c => release (c + 1)) h.drop).seq (sequence stage h.fresh)

/-- The standalone gate starts by counting every owner still live. -/
def usage : Usage := (sequence hold (h.keep ++ h.drop)).seq h.changes

theorem drop_eq (a : Buffer) (free : Nat) :
    (sem .drop a free).2 = release (a.cap + 1) := by
  simp [sem,Buffer.cells,Nat.add_comm]

private theorem held (cs : List Nat) : sequence hold cs = occupancy (cells cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (hold c).seq (sequence hold cs) = _
    rw [ih,show cells (c :: cs) = c + 1 + cells cs by simp [cells],occupancy_add]
    rfl

private theorem released (cs : List Nat) :
    sequence (fun c => release (c + 1)) cs =
      ⟨.ofGate cs.length 0,.ofGate 0 (cells cs),.zero⟩ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (release (c + 1)).seq (sequence _ cs) = _
    rw [ih]
    simp [release,Usage.seq,Demand.ofGate_seq,cells,Nat.add_comm]

private theorem staged (ns : List Nat) :
    sequence stage ns = ⟨.ofGate (ns.map (· + 3)).sum 0,.ofGate (cells ns) 0,.zero⟩ := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (stage n).seq (sequence stage ns) = _
    rw [ih]
    simp [stage,Usage.seq,Demand.ofGate_seq,cells]

theorem changes_eq :
    h.changes = ⟨.ofGate h.steps 0,
      .ofGate (cells h.fresh - cells h.drop) (cells h.drop - cells h.fresh),.zero⟩ := by
  rw [changes,released,staged]
  simp [Usage.seq,Demand.ofGate_seq,steps]

theorem usage_initial : h.usage = (occupancy h.initial).seq h.changes := by
  rw [usage,held]
  simp [initial,cells]

/-- Releasing before staging attains the minimum possible peak.
The refund is precisely the excess over final occupancy. -/
theorem usage_eq :
    h.usage = ⟨.ofGate h.steps 0,.ofGate h.peak (h.peak - h.final),.zero⟩ := by
  rw [usage_initial,changes_eq]
  simp only [occupancy,Usage.seq,Demand.seq,Demand.zero,Usage.mk.injEq,
    peak,initial,final,Demand.ofGate,Demand.mk.injEq]
  omega

theorem valid : h.usage.Valid := by
  simp [usage_eq,Usage.Valid]

theorem live : h.usage.cells.net = ↑h.final := by
  simp only [usage_eq,Demand.ofGate,peak]
  omega

theorem fits (b : Budget) :
    h.usage.Fits b ↔ h.steps ≤ b.steps ∧ h.initial ≤ b.cells ∧ h.final ≤ b.cells := by
  simp [usage_eq,Usage.Fits,peak,Demand.ofGate,Demand.zero,Nat.max_le]

theorem remaining (b : Budget) :
    h.usage.remaining b = ⟨b.steps - h.steps,b.cells - h.final,b.frames⟩ := by
  simp only [Usage.remaining,Demand.remaining,usage_eq,peak,Demand.ofGate,
    Demand.zero,Budget.mk.injEq]
  omega

theorem refund : h.usage.cells.remaining h.usage.cells.peak = h.peak - h.final := by
  rw [Demand.remaining,live,usage_eq]
  simp only [Demand.ofGate]
  omega

theorem regrant_eq (b : Budget) :
    regrant b h.usage = ⟨b.steps - h.steps,b.cells,b.frames⟩ := by
  rw [regrant,remaining]

/-- Any valid receipt with the same endpoints must cover both sets of
owners, even if its release and staging order differs. -/
theorem least_peak {other : Usage} (good : other.Valid)
    (start : h.initial ≤ other.cells.peak) (finish : other.cells.net = ↑h.final) :
    h.usage.cells.peak ≤ other.cells.peak := by
  have net := good.2.1
  rw [Demand.Valid,finish] at net
  rw [usage_eq]
  exact Nat.max_le.mpr ⟨start,Int.ofNat_le.mp net⟩

/-- At each fresh input the space left after the earlier writes suffices
for the `enough` premise of `Owner.stage_eq`. -/
theorem stage_room {b : Budget} (paid : h.usage.Fits b) {earlier later : List Nat} {n : Nat}
    (order : h.fresh = earlier ++ n :: later) :
    n + 1 ≤ b.cells - (cells h.keep + cells earlier) := by
  have bound := ((h.fits b).mp paid).2.2
  simp only [final,order,cells,List.map_append,List.sum_append,List.map_cons,
    List.sum_cons] at bound ⊢
  omega

variable {α β γ δ : Type} {u before : Usage} {b : Budget}

/-- Pay the handoff, then resume the next procedure on its live inputs.
A denial at either gate produces no receipt. -/
def resume (q : Prog Op α β) (x : α) (grant : Budget) : Option (β × Usage) :=
  if h.usage.Fits grant then
    (funded q (occupancy h.final) x (regrant grant h.usage)).map fun r =>
      (r.1,compose h.usage r.2)
  else none

theorem resume_eq (q : Prog Op α β) (x : α) (grant : Budget) :
    h.resume q x grant = funded q h.usage x grant := by
  by_cases paid : h.usage.Fits grant
  · rw [resume,ite_eq_left paid,rebase_at h.valid paid h.live]
  · simp [resume,funded,paid]

theorem compose_eq (start : u.cells.net = ↑h.initial) :
    compose u h.usage = u.seq h.changes := by
  rw [usage_initial,compose_occupancy start]

/-- The previous call includes initial occupancy. Only releases and
fresh writes are additional work when replaying the whole sequence. -/
theorem sequential (prior : u.Valid) (paid : u.Fits b) (start : u.cells.net = ↑h.initial)
    (q : Prog Op α β) (x : α) :
    funded q (u.seq h.changes) x b =
      (h.resume q x (regrant b u)).map fun r => (r.1,compose u r.2) := by
  have combined := h.compose_eq start
  have gate : (u.seq h.changes).Fits b ↔ h.usage.Fits (regrant b u) := by
    rw [← combined,compose_fits prior,and_iff_right paid]
  rw [resume_eq]
  by_cases ok : (u.seq h.changes).Fits b
  · have rest : (u.seq h.changes).remaining b = h.usage.remaining (regrant b u) := by
      rw [← combined]
      exact compose_remaining prior (by rwa [combined])
    simp only [funded,ok,gate.mp ok,ite_true,rest,Option.map_map,Function.comp_def]
    rw [usage_initial]
    simp only [Usage.seq_assoc,compose_occupancy start]
  · simp [funded,ok,mt gate.mpr ok]

/-- The previous result account establishes the handoff's starting charge. -/
theorem carry {i : Account α} {j : Account β} {p : Prog Op α β} {x : α} {y : β}
    (shape : Shape i j p) (ok : before.Valid) (loaded : before.cells.net = i.cells x)
    (first : funded p before x b = some (y,u)) (start : j.cells y = h.initial)
    (q : Prog Op γ δ) (a : γ) :
    funded q (u.seq h.changes) a b =
      (h.resume q a (regrant b u)).map fun r => (r.1,compose u r.2) := by
  obtain ⟨good,paid,count,_⟩ := funded_balance shape ok loaded first
  exact h.sequential good paid (by rw [count,start]) q a

/-- A successful continuation leaves exactly the owners in its result
account, ready to serve as the input of another handoff. -/
theorem balance {i : Account α} {j : Account β} {q : Prog Op α β} {x : α} {y : β}
    (shape : Shape i j q) (loaded : h.final = i.cells x)
    (done : h.resume q x b = some (y,u)) :
    u.Valid ∧ u.Fits b ∧ u.cells.net = j.cells y ∧ u.frames.net = 0 := by
  rw [resume_eq] at done
  obtain ⟨good,paid,count,frames⟩ := funded_balance shape h.valid (by rw [h.live,loaded]) done
  exact ⟨good,paid,count,by rw [frames,usage_eq]; rfl⟩

/-- Keep the destination and supply a new dense source. -/
def extend (cap n : Nat) : Handoff := ⟨[cap],[],[n]⟩

theorem extend_changes (cap n : Nat) : (extend cap n).changes = stage n := by
  change Usage.zero.seq ((stage n).seq .zero) = _
  rw [Usage.zero_seq,Usage.seq_zero (stage_valid _)]

theorem extend_eq (cap n : Nat) : (extend cap n).usage = (hold cap).seq (stage n) := by
  rw [usage_initial,extend_changes]
  rfl

theorem extend_boundary (cap n : Nat) :
    occupancy (extend cap n).final = (hold cap).seq (hold n) :=
  occupancy_add (cap + 1) (n + 1)

/-- The destination retains all spare capacity. The new source is dense. -/
theorem extend_prior (dst : Buffer) (xs : List Word) (bound : Nat) :
    occupancy (extend dst.cap xs.length).final =
      ((Origin.resume bound).prior dst.data.length dst.spare).seq
        ((Origin.resume bound).prior xs.length 0) := by
  have cap : dst.data.length + dst.spare = dst.cap :=
    Nat.add_sub_of_le dst.fits
  rw [extend_boundary,Origin.prior,Origin.prior,cap,Nat.add_zero]

/-- Both arrays resume at the typed boundary. The incoming source has
zero spare and has already paid for its one staging pass. -/
theorem extend_call (dst : Buffer) (xs : List Word) (args : α)
    (prior : u.Valid) (paid : u.Fits b) (start : u.cells.net = ↑(dst.cap + 1))
    (q : Prog Op (Buffer × Buffer × α) β) :
    let x := (dst,Buffer.ofList xs,args)
    let next := regrant b u
    let load := (hold dst.cap).seq (stage xs.length)
    funded q (u.seq (stage xs.length)) x b =
      if load.Fits next then
        (funded q ((hold dst.cap).seq (hold xs.length)) x (regrant next load)).map fun r =>
          (r.1,compose (u.seq (stage xs.length)) r.2)
      else none := by
  intro x next load
  have eq := (extend dst.cap xs.length).sequential prior paid start q x
  rw [extend_changes,resume,extend_eq,extend_boundary] at eq
  rw [eq]
  dsimp only [next,load]
  split
  · simp only [Option.map_map,Function.comp_def,← compose_assoc,compose_hold start]
  · rfl

end Handoff
end Lorenz.Owner
