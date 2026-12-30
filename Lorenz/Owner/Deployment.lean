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

def Agrees (xs : List Word) (expected : Option Observation) : Publication → Prop
  | .denied => False
  | .invalid => expected = none
  | .offer ws => ∃ r, expected = some r ∧ decode xs ws = some r

private theorem offered {xs wire expected} (h : Reports xs wire expected) :
    Agrees xs expected ((wire.map Publication.offer).getD .invalid) := by
  cases wire <;> cases expected <;> simp_all [Reports,Agrees]

namespace Artifact
variable {p : Named.Procedure} {limit : Nat} (a : Artifact p limit)
    (xs args : List Word) (arity : a.keys.length = args.length)
    (fuel space depth : Word) (b : Budget)

theorem protocol (fits : xs.length < 2^32) :
    let pub := a.entry.publication [xs] (fuel::space::depth::args) b
    if a.entry.admitted [xs.length] b then
      Agrees xs (a.request xs args arity fuel space depth) pub
    else pub = .denied := by
  simp only [Entry.publication, show sizes [xs] = [xs.length] from rfl]
  split
  · rename_i paid
    have h := ((a.script.improve.admitted (params a.keys) limit xs.length b).mp paid).1
    exact offered (a.offer xs args arity fuel space depth h fits)
  · rfl

/-- A certificate for any chosen image connects a procedure invocation
to both meters on arbitrary guest memory. The host retains the prefix.
The guest cost is bounded at this input length and across the deployment. -/
theorem deployed {bytes : ByteArray} (c : Certificate a.entry bytes)
    (steps cells frames calls : Word) (mem : Memory.Words) (host : List Word → Bool)
    (fits : xs.length < 2^32) :
    let words := fuel::space::depth::args
    let outer := allowance steps cells frames
    let pub := a.entry.publication [xs] words outer
    let expected := some (pub.finish calls.toNat host)
    let used := (a.entry.provider.pass [xs] words).1.sink.high
    let go := fun watch => Memory.invokeMeter c.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls words host watch
    (if a.entry.admitted [xs.length] outer then
      Agrees xs (a.request xs args arity fuel space depth) pub else pub = .denied) ∧
    ∃ cost : Wasm.Cost, go {} = (expected,cost) ∧
      go (Memory.regions c.plan [xs.length] used) = (expected,cost) ∧
      cost.Le (c.plan.boundAt [xs.length]) ∧ cost.Le c.deployment.toCost := by
  refine ⟨a.protocol xs args arity fuel space depth _ fits,?_⟩
  have count : (fuel::space::depth::args).length = (params a.keys).length := by simp [params,arity]
  have run := a.script.improve.deployed (params a.keys) limit c xs (fuel::space::depth::args)
    steps cells frames calls mem host fits count
  simp only [Entry.run_publication] at run
  exact run

end Artifact
end Lorenz.Owner
