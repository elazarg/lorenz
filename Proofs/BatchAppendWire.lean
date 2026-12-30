import Proofs.BatchAppendBytes
import Proofs.BatchAppend

/-!
# Reading an append proposal from the checked guest

The guest proposes an appended suffix and eight receipt words. A funded
reservation refusal proposes the receipt alone. Inverting the owner's decoder recovers
the full packet, including its length, tag and refunds.
-/
namespace Lorenz.Library.BatchAppend
open Plugin Scalar
open Owner (Observation)

private abbrev word (n : Nat) : Word := BitVec.ofNat 32 n

def footer (left : Bool) (capacity : Nat) (u : Usage) : List Word :=
  [if left then 1 else 2, word capacity,
    word u.steps.peak, word (u.steps.remaining u.steps.peak),
    word u.cells.peak, word (u.cells.remaining u.cells.peak),
    word u.frames.peak, word (u.frames.remaining u.frames.peak)]

private def branch (left : Bool) (data : List Word) (spare : Nat) : Fact.Tree :=
  let x := Fact.Tree.pair (.atom spare) (.words data)
  if left then .inl x else .inr x

private theorem refund (peak give : Nat) :
    (Demand.ofGate peak give).remaining peak = give := by
  simp only [Demand.ofGate,Demand.remaining]
  omega

private theorem unique {data head words : List Word} {left : Bool} {extra : Fact.Tree}
    {spare : Nat} {u : Usage} (short : head.length ≤ 8)
    (ok : Owner.decode data head = some (.pair (branch left words spare) extra,u)) :
    data ++ head = words ++ footer left (words.length + spare) u := by
  rw [Owner.decode.eq_def] at ok
  split at ok
  · rename_i tag cap s sr c cr f fr suffix
    have nil : suffix = [] := by simp at short; exact short
    subst suffix
    simp only [List.append_nil] at ok
    cases left <;> (repeat' split at ok) <;> simp [Owner.Tag.pack,branch] at ok
    all_goals
      rcases ok with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
      rename_i yes le
      have peak (a b : Nat) : (Demand.ofGate a b).peak = a := rfl
      simp [footer,yes,word,Nat.add_sub_of_le le,peak,refund]
  · contradiction

private theorem packet_of_read {dst src ws suffix : List Word} {left : Bool}
    {spare : Nat} {u : Usage} {other : Fact.Tree}
    (ok : Owner.Extend.read dst src 0 ws =
      some (.pair (branch left (dst ++ suffix) spare) other,u)) :
    ws = suffix ++ footer left ((dst ++ suffix).length + spare) u := by
  cases h : Owner.readFooter (dst ++ ws) with
  | none => simp [Owner.Extend.read,h] at ok
  | some o =>
    rcases o with ⟨dest,u'⟩
    cases dest <;> simp [Owner.Extend.read,h] at ok
    obtain ⟨⟨rfl,_⟩,rfl⟩ := ok
    suffices dst ++ ws = dst ++ (suffix ++ footer left ((dst ++ suffix).length + spare) u') from
      List.append_cancel_left this
    rw [← List.append_assoc]
    unfold Owner.readFooter at h
    simpa only [List.take_append_drop] using unique (short := by simp only [List.length_drop]; omega) h

/-- Success sends the source, including its empty case. Refusal sends
only the eight words reporting the original destination and refunds. -/
def packet (dst src : List Word) (space : Nat) : List Word :=
  let d := dst.length
  let n := src.length
  let u := charge d n space
  if fits d n space then src ++ footer true (max (d+n) (grow d n)) u
  else footer false d u

theorem packet_eq {dst src ws : List Word} {space : Nat}
    (ok : Owner.Extend.read dst src 0 ws = some (observation dst src space)) :
    ws = packet dst src space := by
  simp only [observation] at ok
  unfold packet
  dsimp only
  split <;> rename_i h
  · rw [ite_eq_left h] at ok
    have a := packet_of_read (left := true) (suffix := src)
      (spare := grow dst.length src.length - (dst.length+src.length)) ok
    rw [List.length_append] at a
    rwa [show max (dst.length+src.length) (grow dst.length src.length) =
      dst.length+src.length+(grow dst.length src.length - (dst.length+src.length)) by omega]
  · rw [ite_eq_right h] at ok
    have a := packet_of_read (dst := dst) (src := src) (ws := ws) (left := false)
      (suffix := []) (spare := 0) (u := charge dst.length src.length space)
      (other := Pass.tail src) (by simpa [branch,Pass.buffer] using ok)
    simpa using a

/-- Apply the caller's policy to the reconstructed owners and receipt. -/
def acknowledge (dst src : List Word) (host : Observation → Bool) (ws : List Word) : Bool :=
  ((Owner.Extend.read dst src 0 ws).map host).getD false

def interpret (dst src : List Word) (out : Outcome) : Nat × Option Observation :=
  (out.status,out.sent.bind (Owner.Extend.read dst src 0))

def spent (r : Nat × Option Observation) : Nat := if r.2.isSome then 1 else 0

def settle (x : Option Observation) (calls : Nat) (host : Observation → Bool) :
    Nat × Option Observation :=
  match x with
  | none => (1,none)
  | some o => if 0 < calls then (if host o then 4 else 3,some o) else (2,none)

private theorem agree (dst src : List Word) (fuel space depth : Word) (outer : Budget)
    (x : Option Observation) (calls : Nat) (host : Observation → Bool) (pub : Publication)
    (ok : if Funded src.length outer then
      Owner.Agrees .extend (input dst src fuel space depth) x pub else pub = .denied) :
    let out := pub.finish calls (acknowledge dst src host)
    let r := if Funded src.length outer then settle x calls host else (0,none)
    interpret dst src out = r ∧ out.spent = spent r ∧ out.spent ≤ calls ∧
      out.sent.map (Owner.Extend.read dst src 0) = r.2.map some := by
  dsimp only
  by_cases paid : Funded src.length outer
  · rw [ite_eq_left paid] at ok ⊢
    cases pub with
    | denied => contradiction
    | invalid =>
      change x = none at ok
      simp [ok,settle,Publication.finish,Outcome.spent,interpret,spent]
    | offer ws =>
      obtain ⟨out,rfl,wire⟩ := ok
      change Owner.Extend.read dst src 0 ws = some out at wire
      cases calls <;> simp [settle,Publication.finish,Outcome.spent,
        interpret,spent,acknowledge,wire]
  · rw [ite_eq_right paid] at ok ⊢
    subst pub
    simp [Publication.finish,Outcome.spent,interpret,spent]

/-- The outer grant gates the scan. The logical grant gates the proposal,
including a funded right arm that preserves both owners. -/
def expected (dst src : List Word) (grant outer : Budget) (calls : Nat)
    (host : Observation → Bool) : Nat × Option Observation :=
  if Funded src.length outer then settle (logical dst src grant) calls host else (0,none)

def left (o : Observation) : Bool :=
  match o.1 with
  | .pair (.inl _) _ => true
  | _ => false

theorem left_observation (dst src : List Word) (space : Nat) :
    left (observation dst src space) = true ↔ fits dst.length src.length space := by
  by_cases h : fits dst.length src.length space <;> simp [observation,left,h]

theorem offered_iff (dst src : List Word) (grant outer : Budget) (calls : Nat)
    (host : Observation → Bool) (o : Observation) :
    (expected dst src grant outer calls host).2 = some o ↔
      Funded src.length outer ∧ logical dst src grant = some o ∧ 0 < calls := by
  unfold expected
  split
  · rename_i paid
    rw [and_iff_right paid]
    cases logical dst src grant <;> cases calls <;> simp [settle]
  · rename_i denied
    simp [denied]

theorem spent_iff (dst src : List Word) (grant outer : Budget) (calls : Nat)
    (host : Observation → Bool) :
    spent (expected dst src grant outer calls host) = 1 ↔
      Funded src.length outer ∧
      (charge dst.length src.length grant.cells).Fits grant ∧ 0 < calls := by
  simp only [spent,expected,logical]
  split <;> rename_i h
  · rw [and_iff_right h]
    split <;> rename_i h' <;> cases calls <;> simp [h',settle]
  · simp [h]

/-- A host that accepts only the left arm commits exactly when both grants,
the credit and the peak allocation suffice. -/
theorem accept_left_iff (dst src : List Word) (grant outer : Budget) (calls : Nat) :
    (expected dst src grant outer calls left).1 = 4 ↔
      Funded src.length outer ∧ (charge dst.length src.length grant.cells).Fits grant ∧
      0 < calls ∧ fits dst.length src.length grant.cells := by
  unfold expected logical
  split <;> rename_i h
  · rw [and_iff_right h]
    split <;> rename_i paid
    · rw [and_iff_right paid]
      cases calls <;> simp [settle,left_observation]
    · simp [paid,settle]
  · simp [h]

def raw (dst src : List Word) (fuel space depth steps cells frames calls : Word)
    (mem : Memory.Words) (host : Observation → Bool) (watch : Memory.Access := {}) :=
  Memory.invokeMeter plan bytes mem [word src.length] steps cells frames calls
    [fuel,space,depth,word dst.length] (acknowledge dst src host) watch

def invoke (dst src : List Word) (fuel space depth steps cells frames calls : Word)
    (mem : Memory.Words) (host : Observation → Bool) :=
  (raw dst src fuel space depth steps cells frames calls mem host).1.map (interpret dst src)

private theorem staged {e : Entry} {bs : ByteArray} (c : Certificate e bs)
    (size : e.provider.readers.length = 1) {mem : Memory.Words} {src : List Word}
    (data : Memory.Contains mem 0 src) : Memory.Staged c.plan mem [src] := by
  intro i hi
  rw [c.readers,size] at hi
  have : i = 0 := by omega
  subst i
  simpa [Plan.base,c.dense,Stream.readAt] using data

variable (dst src : List Word) (fuel space depth steps cells frames calls : Word)
    (mem : Memory.Words) (host : Observation → Bool)
    (d : dst.length ≤ 4096) (n : src.length ≤ 4096)
    (loaded : Funded src.length (allowance steps cells frames) → Memory.Contains mem 0 src)
include d n loaded

set_option maxRecDepth 4096 in
/-- Replay the actual bytes both unrestricted and with a watch on every
read and write. Denied transport needs no premise on memory. -/
theorem execute :
    let r := expected dst src (allowance fuel space depth)
      (allowance steps cells frames) calls.toNat host
    let used := (entry.provider.pass [src] [fuel,space,depth,word dst.length]).1.sink.high
    let go := fun mask => raw dst src fuel space depth steps cells frames calls mem host mask
    ∃ (out : Outcome) (fee : Wasm.Cost), go {} = (some out,fee) ∧
      go (Memory.regions plan [src.length] used) = (some out,fee) ∧
      fee.Le (plan.boundAt [src.length]) ∧ fee.Le cap.toCost ∧
      interpret dst src out = r ∧ out.spent = spent r ∧ out.spent ≤ calls.toNat ∧
      out.sent.map (Owner.Extend.read dst src 0) = r.2.map some := by
  let r := input dst src fuel space depth
  have ok : r.Valid 4096 .fresh :=
    ⟨by change src.length < 2^32; omega, Nat.le_refl 0,
      by change dst.length < 2^32; omega, Nat.le_refl 0,d⟩
  have words : artifact.format.words .fresh r = [fuel,space,depth,word dst.length] := by
    rw [layout.1]
    rfl
  have paid : artifact.entry.admitted [r.input.length] (allowance steps cells frames) = true ↔
      Funded src.length (allowance steps cells frames) := admitted _ _
  have hm : artifact.format ≠ .append →
      artifact.entry.admitted [r.input.length] (allowance steps cells frames) = true →
      Memory.Staged certificate.plan mem [r.input] := by
    intro _ h
    exact staged certificate layout.2.2.2.2.1 (loaded (paid.mp h))
  obtain ⟨protocol,fee,plain,watch,per,limit⟩ :=
    artifact.deployed r (count dst src fuel space depth) certificate
      steps cells frames calls mem (acknowledge dst src host) ok hm
  have request : artifact.request r (count dst src fuel space depth) =
      logical dst src (allowance fuel space depth) :=
    request_eq artifact r _ layout.1 rfl rfl rfl n
  rw [request,words,layout.1] at protocol
  simp only [paid] at protocol
  rw [words] at plain watch
  rw [bill] at limit
  exact ⟨_,fee,plain,watch,per,limit,agree dst src fuel space depth _ _ _ _ _ protocol⟩

/-- A declined offer still reaches the host and costs a credit. -/
theorem receipt :
    invoke dst src fuel space depth steps cells frames calls mem host =
      some (expected dst src (allowance fuel space depth)
        (allowance steps cells frames) calls.toNat host) := by
  obtain ⟨_,_,plain,_,_,_,result,_⟩ :=
    execute dst src fuel space depth steps cells frames calls mem host d n loaded
  simp only [invoke,plain,Option.map_some,result]

theorem offered (o : Observation) :
    (invoke dst src fuel space depth steps cells frames calls mem host).bind Prod.snd = some o ↔
      Funded src.length (allowance steps cells frames) ∧
      logical dst src (allowance fuel space depth) = some o ∧ 0 < calls.toNat := by
  rw [receipt dst src fuel space depth steps cells frames calls mem host d n loaded]
  exact offered_iff ..

/-- The exact on-wire payload. In particular, the refused branch sends
no data from provisional scratch. -/
theorem wire :
    (raw dst src fuel space depth steps cells frames calls mem host).1.bind Outcome.sent =
      if Funded src.length (allowance steps cells frames) ∧
          (charge dst.length src.length space.toNat).Fits (allowance fuel space depth) ∧
          0 < calls.toNat
      then some (packet dst src space.toNat) else none := by
  obtain ⟨out,_,plain,_,_,_,_,cost,_,read⟩ :=
    execute dst src fuel space depth steps cells frames calls mem host d n loaded
  simp only [plain,Option.bind_some]
  split <;> rename_i h
  · have sent := (offered_iff dst src (allowance fuel space depth)
      (allowance steps cells frames) calls.toNat host (observation dst src space.toNat)).mpr
        ⟨h.1,by unfold logical; exact ite_eq_left h.2.1,h.2.2⟩
    rw [sent] at read
    cases s : out.sent <;> rw [s] at read
    · contradiction
    · exact congrArg some (packet_eq (Option.some.inj read))
  · have no : out.spent ≠ 1 := by
      rw [cost]
      exact mt (spent_iff ..).mp h
    cases s : out.sent
    · rfl
    · simp [Outcome.spent,s] at no

end Lorenz.Library.BatchAppend
