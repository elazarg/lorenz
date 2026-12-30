import Lorenz.Wasm.DirectDecode
import Lorenz.Wasm.DirectRun

/-!
# Invoke a function directly from its bytes

No gate length, source plan, scratch offset or cost annotation is
supplied. The export's signature determines the number of arguments.
Every other local starts at zero.
-/
namespace Lorenz.Wasm.Direct

def invoke (fuel : Nat) (bytes : ByteArray) (name : String) (params : List Word)
    (mem : Nat → Word) (host : Host) : Trace := do
  let entry ← (decode bytes name).toOption
  guard (params.length = entry.arity)
  run fuel entry.pages host entry.code ⟨fun i => params[i]?.getD 0, mem, none⟩ []

theorem of_runs {bytes : ByteArray} {name : String} {entry : Function}
    {params : List Word} {mem : Nat → Word} {host : Host} {out : Flow} {fee : Cost}
    (ok : (decode bytes name).toOption = some entry)
    (arity : params.length = entry.arity)
    (h : Runs entry.pages host entry.code ⟨fun i => params[i]?.getD 0, mem, none⟩ [] out fee)
    {fuel : Nat} (enough : fee.ops ≤ fuel) :
    invoke fuel bytes name params mem host = some (out,fee) := by
  simp only [invoke,ok,bind,Option.bind_some,arity,guard,ite_true]
  exact h fuel enough

end Lorenz.Wasm.Direct
