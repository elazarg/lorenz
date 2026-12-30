import Proofs.BatchAppendPass

/-! Fresh dense owners at the batch worker's append boundary. The owner
grant covers staging both arrays as well as the typed procedure. A
funded reservation refusal still reports both original owners. -/
namespace Lorenz.Library.BatchAppend
open Scalar Owner

def live (d n : Nat) := d+n+2

def grow (d n : Nat) := if n = 0 then 0 else max (d+n) (2*d)

abbrev fits (d n space : Nat) := live d n + grow d n ≤ space

/-- Peak and refund for the whole request. A successful resize releases
the old allocation only after acquiring the new one. A failed reservation
returns its unused write and copy credit. -/
def charge (d n space : Nat) : Usage :=
  if n = 0 then
    ⟨.ofGate (d+12) 0, .ofGate (live d n) 0, ⟨2,0⟩⟩
  else if fits d n space then
    ⟨.ofGate (2*d+8*n+12) 0, .ofGate (live d n + grow d n) d, ⟨2,0⟩⟩
  else
    ⟨.ofGate (2*d+5*n+11) (d+n), .ofGate (live d n) 0, ⟨2,0⟩⟩

def observation (dst src : List Word) (space : Nat) : Observation :=
  let d := dst.length
  let n := src.length
  let dest : Fact.Tree := if fits d n space then
    .inl (.pair (.atom (grow d n - (d+n))) (.words (dst ++ src)))
  else .inr (Pass.buffer dst)
  (.pair dest (Pass.tail src),charge d n space)

def logical (dst src : List Word) (b : Budget) : Option Observation :=
  if (charge dst.length src.length b.cells).Fits b then
    some (observation dst src b.cells)
  else none

theorem paid_iff (d n : Nat) (b : Budget) :
    (charge d n b.cells).Fits b ↔
      live d n ≤ b.cells ∧ 2 ≤ b.frames ∧ (charge d n b.cells).steps.peak ≤ b.steps := by
  unfold charge
  split <;> (try split) <;> simp only [Usage.Fits,Demand.ofGate,fits] at * <;> omega

theorem denied_iff (dst src : List Word) (b : Budget) :
    logical dst src b = none ↔
      b.cells < live dst.length src.length ∨ b.frames < 2 ∨
      b.steps < (charge dst.length src.length b.cells).steps.peak := by
  simp only [logical,paid_iff]
  split <;> simp <;> omega

/-- A grant between the two step prices can pay for a refused resize.
One more cell at the allocation threshold instead triggers a write pass
that this grant cannot pay for. -/
theorem refusal_window (dst src : List Word) (fuel space : Nat) (pos : src.length ≠ 0)
    (enough : 2*dst.length + 5*src.length + 11 ≤ fuel)
    (short : fuel < 2*dst.length + 8*src.length + 12) :
    (logical dst src ⟨fuel,space,2⟩).isSome ↔ live dst.length src.length ≤ space ∧
      space < live dst.length src.length + grow dst.length src.length := by
  simp only [logical,charge,ite_eq_right pos]
  by_cases room : fits dst.length src.length space
  · simp [room,Usage.Fits,Demand.ofGate,Nat.not_le.mpr short,Nat.not_lt.mpr room]
  · simp [room,Usage.Fits,Demand.ofGate,enough,Nat.lt_of_not_ge room]

private def prior (d n : Nat) := Extend.prior .fresh d n 0 0

private theorem free (d n : Nat) (b : Budget) :
    ((prior d n).remaining b).cells = b.cells - live d n := by
  simp only [prior,Extend.prior,Origin.prior,stage,Usage.remaining,Usage.seq,
    Demand.seq,Demand.remaining,Demand.ofGate,live]
  omega

/-- The use of a projected plan is justified by its witness for this
procedure. The tagged output, peak and net charges come from its typed
execution on the exact input assembled by the artifact. -/
private theorem projected {p : Named.Procedure} (a : Artifact p 4096 .fresh)
    (r : Invocation) (arity : a.keys.length = r.args.length) (fmt : a.format = .extend)
    (dstSpare : r.dstSpare = 0) (spare : r.spare = 0) (args : r.args = [])
    (q : Observation) (ok : Pass.project p (Pass.input r.dst r.input)
      (r.space.toNat - live r.dst.length r.input.length) = some q) :
    a.request r arity = Owner.result ⟨r.fuel.toNat,r.space.toNat,r.depth.toNat⟩
      (prior r.dst.length r.input.length) q := by
  let x := a.format.pack r arity _ a.layoutOk
  let b : Budget := ⟨r.fuel.toNat,r.space.toNat,r.depth.toNat⟩
  have input : (Named.layout p.params).measure.view x.val = Pass.input r.dst r.input := by
    rw [x.property,fmt]
    simp only [Format.view,dstSpare,spare,args,Static.bufferSize,owned_spare]
    rfl
  have fee : a.format.prior .fresh r = prior r.dst.length r.input.length := by
    rw [fmt,Format.prior,dstSpare,spare]
    rfl
  obtain ⟨w,_,eval⟩ := Option.bind_eq_some_iff.mp ok
  unfold Artifact.request
  rw [fee]
  exact (w.funded_result x.val (prior r.dst.length r.input.length) (Extend.prior_valid ..) b q (by
    rw [input,free]; exact eval)).symm

private theorem room (d n space : Nat) (pos : n ≠ 0) :
    max (d+n) (2*d) ≤ space - live d n ↔ fits d n space := by
  simp only [fits,grow,ite_eq_right pos]
  omega

private theorem billed (dst src : List Word) (space : Nat) :
    (prior dst.length src.length).seq
      (Pass.attempt dst src (space - live dst.length src.length)).2 =
      charge dst.length src.length space := by
  simp only [Pass.attempt,charge]
  split
  · rename_i empty
    simp [Pass.accepted,Pass.pass,prior,Extend.prior,Origin.prior,stage,empty,live,
      Usage.seq,Usage.invoke,Usage.tick,Demand.seq,Demand.zero,Demand.ofGate] <;> omega
  · rename_i pos
    simp only [room _ _ _ pos]
    split <;>
      simp [Pass.accepted,Pass.refused,Pass.pass,prior,Extend.prior,Origin.prior,stage,live,grow,pos,
        Usage.seq,Usage.invoke,Usage.tick,Demand.seq,Demand.zero,Demand.ofGate] <;> omega

private theorem report (dst src : List Word) (b : Budget) :
    result b (prior dst.length src.length)
      (Pass.attempt dst src (b.cells - live dst.length src.length)) = logical dst src b := by
  simp only [result,billed,logical]
  split
  · rename_i h
    have paid := ((paid_iff ..).mp h).1
    simp only [observation,Pass.attempt]
    by_cases e : src.length = 0
    · have yes : fits dst.length src.length b.cells := by simp only [fits,grow,e,ite_true] at *; omega
      simp only [ite_eq_left e,ite_eq_left yes,grow,Nat.zero_sub]
      rfl
    · simp only [ite_eq_right e,room _ _ _ e]
      split
      · rw [grow,ite_eq_right e]; rfl
      · rfl
  · rfl

/-- Any artifact for the fresh, two-array append has this logical result.
Only the stream width needs a bound here. The deployment separately
checks the scalar representation of the retained destination length. -/
theorem request_eq (a : Artifact Append.provider 4096 .fresh) (r : Invocation)
    (arity : a.keys.length = r.args.length) (fmt : a.format = .extend)
    (dstSpare : r.dstSpare = 0) (spare : r.spare = 0) (args : r.args = [])
    (small : r.input.length ≤ 4096) :
    a.request r arity = logical r.dst r.input ⟨r.fuel.toNat,r.space.toNat,r.depth.toNat⟩ := by
  rw [projected a r arity fmt dstSpare spare args _ (Pass.evaluated _ _ _ small)]
  exact report ..

end Lorenz.Library.BatchAppend
