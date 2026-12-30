import Lorenz.Owner.Call
import Lorenz.Owner.Memory

/-!
# From the typed owning call to certified bytes

A transport rejection precedes the source attempt. Once funded, the
offer decodes to the exact source result, or the source grant is denied.
The transport's credit and the host decision determine the final status.
-/
namespace Lorenz.Owner
open Plugin Scalar

def Agrees (kind : Format) (r : Invocation) (expected : Option Observation) : Publication → Prop
  | .denied => False
  | .invalid => expected = none
  | .offer ws => ∃ out, expected = some out ∧ kind.read r ws = some out

private theorem offered {kind : Format} {r : Invocation} {wire : Option (List Word)}
    {expected : Option Observation} (h : wire.map (kind.read r) = expected.map some) :
    Agrees kind r expected ((wire.map Publication.offer).getD .invalid) := by
  cases wire <;> cases expected <;> simp_all [Agrees]

namespace Artifact
variable {p : Named.Procedure} {limit : Nat} {o : Origin} (a : Artifact p limit o)
    (r : Invocation) (arity : a.keys.length = r.args.length) (b : Budget)

theorem protocol (valid : r.Valid limit o) :
    let pub := a.entry.publication [r.input] (a.format.words o r) b
    if a.entry.admitted [r.input.length] b then
      Agrees a.format r (a.request r arity) pub
    else pub = .denied := by
  simp only [Entry.publication, show sizes [r.input] = [r.input.length] from rfl]
  split
  · rename_i paid
    have h := a.code.within paid
    exact offered (a.offer r arity valid h)
  · rfl

/-- A certificate for any chosen image connects a procedure invocation
to both meters. Only an admitted scan requires the reader's words.
The guest cost is bounded at this input length and across the deployment. -/
theorem deployed {bytes : ByteArray} (c : Certificate a.entry bytes)
    (steps cells frames calls : Word) (mem : Memory.Words) (host : List Word → Bool)
    (valid : r.Valid limit o)
    (loaded : a.format ≠ .append → a.entry.admitted [r.input.length] (allowance steps cells frames) →
      Memory.Staged c.plan mem [r.input]) :
    let words := a.format.words o r
    let outer := allowance steps cells frames
    let pub := a.entry.publication [r.input] words outer
    let expected := some (pub.finish calls.toNat host)
    let used := (a.entry.provider.pass [r.input] words).1.sink.high
    let go := fun watch => Memory.invokeMeter c.plan bytes mem [BitVec.ofNat 32 r.input.length]
      steps cells frames calls words host watch
    (if a.entry.admitted [r.input.length] outer then
      Agrees a.format r (a.request r arity) pub else pub = .denied) ∧
    ∃ cost : Wasm.Cost, go {} = (expected,cost) ∧
      go (Memory.regions c.plan [r.input.length] used) = (expected,cost) ∧
      cost.Le (c.plan.boundAt [r.input.length]) ∧ cost.Le c.deployment.toCost := by
  refine ⟨a.protocol r arity _ valid,?_⟩
  have count := a.count r arity
  have fits := valid.fits
  simp only [entry,format] at c loaded count ⊢
  generalize a.code = code at c loaded count ⊢
  generalize code.format.words o r = words at count ⊢
  cases code with
  | append s _ =>
    have run := s.improve.deployed (params (o.keys a.keys)) limit c r.input words
      steps cells frames calls mem host fits count
    simp only [Entry.run_publication] at run
    exact run
  | rewrite b _ _ | extend b _ _ =>
    obtain ⟨plain,watch,_⟩ := c.deployed_meter [r.input] words steps cells frames calls mem host
      (by simpa [sizes,span] using fits) rfl count (loaded (by simp [Lowering.format]))
    have bound := c.plan.tally_le_boundAt [r.input] words steps cells frames calls
    simp only [Entry.run_publication] at plain watch
    exact ⟨_,plain,watch,bound,bound.trans (c.boundAt_le_deployment _ rfl)⟩

end Artifact
end Lorenz.Owner
