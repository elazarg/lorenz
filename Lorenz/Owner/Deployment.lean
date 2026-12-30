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

def Agrees (kind : Format) (xs : List Word) (expected : Option Observation) : Publication → Prop
  | .denied => False
  | .invalid => expected = none
  | .offer ws => ∃ r, expected = some r ∧ kind.read xs ws = some r

private theorem offered {kind : Format} {xs : List Word} {wire : Option (List Word)}
    {expected : Option Observation} (h : wire.map (kind.read xs) = expected.map some) :
    Agrees kind xs expected ((wire.map Publication.offer).getD .invalid) := by
  cases wire <;> cases expected <;> simp_all [Agrees]

namespace Artifact
variable {p : Named.Procedure} {limit : Nat} {o : Origin} (a : Artifact p limit o)
    (xs args : List Word) (arity : a.keys.length = args.length)
    (fuel space depth spare : Word) (b : Budget)

theorem protocol (fits : xs.length < 2^32) (room : spare.toNat ≤ o.bound) :
    let pub := a.entry.publication [xs] (fuel::space::depth::o.words spare args) b
    if a.entry.admitted [xs.length] b then
      Agrees a.format xs (a.request xs args arity fuel space depth spare) pub
    else pub = .denied := by
  simp only [Entry.publication, show sizes [xs] = [xs.length] from rfl]
  split
  · rename_i paid
    have h := a.code.within paid
    exact offered (a.offer xs args arity fuel space depth spare room h fits)
  · rfl

/-- A certificate for any chosen image connects a procedure invocation
to both meters. Only an admitted full-buffer pass requires staged input.
The guest cost is bounded at this input length and across the deployment. -/
theorem deployed {bytes : ByteArray} (c : Certificate a.entry bytes)
    (steps cells frames calls : Word) (mem : Memory.Words) (host : List Word → Bool)
    (fits : xs.length < 2^32) (room : spare.toNat ≤ o.bound)
    (loaded : a.format ≠ .append → a.entry.admitted [xs.length] (allowance steps cells frames) →
      Memory.Staged c.plan mem [xs]) :
    let words := fuel::space::depth::o.words spare args
    let outer := allowance steps cells frames
    let pub := a.entry.publication [xs] words outer
    let expected := some (pub.finish calls.toNat host)
    let used := (a.entry.provider.pass [xs] words).1.sink.high
    let go := fun watch => Memory.invokeMeter c.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls words host watch
    (if a.entry.admitted [xs.length] outer then
      Agrees a.format xs (a.request xs args arity fuel space depth spare) pub else pub = .denied) ∧
    ∃ cost : Wasm.Cost, go {} = (expected,cost) ∧
      go (Memory.regions c.plan [xs.length] used) = (expected,cost) ∧
      cost.Le (c.plan.boundAt [xs.length]) ∧ cost.Le c.deployment.toCost := by
  refine ⟨a.protocol xs args arity fuel space depth spare _ fits room,?_⟩
  have count : (fuel::space::depth::o.words spare args).length = (params (o.keys a.keys)).length := by
    simp [params,o.arity spare arity]
  simp only [entry,format] at c loaded ⊢
  generalize a.code = code at c loaded ⊢
  cases code with
  | append s _ =>
    have run := s.improve.deployed (params (o.keys a.keys)) limit c xs (fuel::space::depth::o.words spare args)
      steps cells frames calls mem host fits count
    simp only [Entry.run_publication] at run
    exact run
  | rewrite b _ _ =>
    let words := fuel::space::depth::o.words spare args
    obtain ⟨plain,watch,_⟩ := c.deployed_meter [xs] words steps cells frames calls mem host
      (by simpa [sizes,span] using fits) rfl count (loaded (by simp [Lowering.format]))
    have bound := c.plan.tally_le_boundAt [xs] words steps cells frames calls
    simp only [Entry.run_publication] at plain watch
    exact ⟨_,plain,watch,bound,bound.trans (c.boundAt_le_deployment _ rfl)⟩

end Artifact
end Lorenz.Owner
