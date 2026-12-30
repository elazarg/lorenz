import Lorenz.Stream.Potential
import Lorenz.Stream.Prefix
import Lorenz.Stream.BySize

/-!
# Finding a width proof

First try the structural quote. To check a tighter request, work backwards
from the final output operations. At a visit boundary a state must carry
enough capacity for the next visit after receiving the per-visit allowance.
Only a table that passes the independent checker may become a quote.
-/
namespace Lorenz.Stream.Width
open Scalar
variable {readers params : List String} {b : Block}

private def Fresh (key : String) (readers params : List String) :=
  key ∉ params ∧ key ∉ (readers.map fun name => "len(" ++ name ++ ")")

local instance (key : String) (readers params : List String) : Decidable (Fresh key readers params) := by
  unfold Fresh; infer_instance

private theorem initial {key : String} (h : Fresh key readers params) (rs : Readers)
    (args : List Word) : (Frame.start readers params rs args).env key = 0 := by
  have none : (Frame.start readers params rs args).vars.lookup key = none := by
    apply List.lookup_eq_none_iff.mpr
    rintro ⟨k,w⟩ hx
    refine bne_iff_ne.mpr ?_
    change key ≠ k
    rintro rfl
    rcases List.mem_append.mp hx with arg | len
    · exact h.1 (List.of_mem_zip arg).1
    · obtain ⟨⟨name,xs⟩,mem,eq⟩ := List.mem_map.mp len
      exact h.2 (List.mem_map.mpr ⟨name,(List.of_mem_zip mem).1,congrArg Prod.fst eq⟩)
  simp [Frame.env,none]

private def certified {c : Cert} {base : Nat} (fresh : Fresh c.key readers params)
    (h : get (c.pre b c.stop) 0 = some base) : Width readers params b where
  witness := some (.table c)
  inferred := (Formula.affine (scans b * c.rate) base).bound
  quote := .exact _
  valid := by
    intro rs args n hs
    have ok : c.keyAt (c.pre b c.stop) (Frame.start readers params rs args) = some base := by
      rw [Cert.keyAt, atKey, initial fresh]
      exact h
    obtain ⟨_,_,peak,_⟩ := c.sound b rs c.stop _ 0 base ok
    simp only [Frame.start,Sink.empty,pay,Demand.ofGate,Nat.zero_add,Nat.zero_max] at peak
    rw [Formula.bound_eval, Formula.eval, Nat.add_comm, Nat.mul_assoc]
    have size : Cert.count rs ≤ n := by
      simpa [Cert.count,Scan.limit,Scan.factor] using (Scan.each 0 "").visits_le rs n hs
    exact Nat.le_trans peak (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)) _)

/-- Search is only a hint. A result is accepted by the proved validator. -/
private def findScan (c : Cert) : Block → Table → Option (Block × Table)
  | .seq _ (.scan (.each 0 _) b), t => some (b,t)
  | .seq a b, t => findScan c a (c.pre b t)
  | .scan (.each 0 _) b, t => some (b,t)
  | _, _ => none

private def suggest (body : Block) (rate : Nat) (key : String) (m : Nat) : Option Cert := do
  let init : Cert := ⟨key,List.replicate m 0,rate⟩
  let (inner,t) ← findScan init body init.stop
  let exit ← t.mapM id
  guard (exit.length == m)
  let mut c := {init with phi := exit}
  for _ in [:m] do
    let costs ← (c.pre inner c.saved).mapM id
    guard (costs.length == m)
    let p := List.zipWith (fun d z => max d (z - rate)) c.phi costs
    if p == c.phi then break
    c := { c with phi := p }
  return c

private def names : Block → List String → List String
  | .seq a b, ks => names a (names b ks)
  | .step (.assign k (.lit _)), ks => k :: ks
  | _, ks => ks

/-- A word that never decides a branch cannot explain an alternation
of output counts. Ignore it before doing any table search. -/
private def guards : Block → List String → List String
  | .seq a b, ks => guards a (guards b ks)
  | .branch g a b, ks =>
    let nested := guards a (guards b ks)
    match g with
    | .cond e => match projection e with
      | some (k, _) => k :: nested
      | none => nested
    | _ => nested
  | .scan _ a, ks => guards a ks
  | _, ks => ks

/-- Only the final comparison and the validated precondition grant a
price. A missed suggestion cannot relax a public contract. -/
private def offer? (readers params : List String) (b : Block) (keys : List String)
    (limit : Loan.Bound) (rate : Nat) : Option (Width readers params b) := Id.run do
  for key in keys do
    for size in [1:9] do
      if let some c := suggest b rate key size then
        if fresh : Fresh c.key readers params then
          match h : get (c.pre b c.stop) 0 with
          | none => continue
          | some _ =>
            let q := certified (b := b) fresh h
            if q.bill.fits limit then return some q
  return none

/-- Search the integer rate by bisection. This is a bounded heuristic.
For one simple scan the acceptance test is usually monotone in the
proposed rate until the slope of the requested price is exceeded.
Every returned solution is independently checked at all lengths. -/
private def table? (readers params : List String) (b : Block) (limit : Loan.Bound) :
    Option (Width readers params b) := Id.run do
  if (b.spend 512).isNone || scans b == 0 then return none
  let tested := guards b []
  let keys := ((names b []).filter tested.contains).eraseDups.take 8
  if keys.isEmpty then return none
  let mut best := none
  let mut lo := 0
  let mut hi := min 512 ((limit.eval 1 - limit.eval 0) / scans b) + 1
  for _ in [:10] do
    if lo >= hi then break
    let mid := (lo + hi) / 2
    match offer? readers params b keys limit mid with
    | some q =>
      best := some q
      hi := mid
    | none => lo := mid + 1
  return best

/-- A short initial delay can pay for a final flush. The linear tail
uses the structural rate, so only the intercept can improve this way. -/
private def delay? (readers params : List String) (b : Block) (limit : Loan.Bound) :
    Option (Width readers params b) := do
  guard ((b.bound false).eval 0 > 0)
  match h : Prefix.estimate? b with
  | none => none
  | some e =>
    guard (e.bound.fits limit)
    return { inferred := e.bound, quote := .exact _, valid := Prefix.sound h readers params
             witness := some (.prefix e.peaks e.rate) }

private def solve? (readers params : List String) (b : Block) (limit : Loan.Bound) :
    Option (Width readers params b) :=
  match table? readers params b limit with
  | some q => delay? readers params b q.bill |>.orElse (fun _ => some q)
  | none => delay? readers params b limit

/-- Keep the old estimate on ties. The extra search is useful when
visits can emit several words or leave a final flush to be priced. -/
def infer (readers params : List String) (b : Block) : Width readers params b := Id.run do
  let q := structural readers params b
  if let some sized := BySize.offer q then return sized
  if q.bill.eval 1 ≤ 1 then return q
  let some better := solve? readers params b q.bill | return q
  if better.bill.eval 0 < q.bill.eval 0 || better.bill.eval 1 < q.bill.eval 1 then
    return better
  return q

/-- A provider may ask for a tighter contract. A client importing the
provider continues to see exactly the price its author published. -/
def publish? (readers params : List String) (b : Block) (requested : Loan.Bound) :
    Option {q : Width readers params b // q.bill = requested} := do
  let q := structural readers params b
  if ok : q.bill.fits requested = true then return ⟨q.publish requested ok,rfl⟩
  if let some sized := BySize.offer q then
    if ok : sized.bill.fits requested = true then return ⟨sized.publish requested ok,rfl⟩
  let proved ← solve? readers params b requested
  if ok : proved.bill.fits requested = true then return ⟨proved.publish requested ok,rfl⟩
  none

end Lorenz.Stream.Width
