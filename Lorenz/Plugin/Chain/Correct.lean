import Lorenz.Plugin.Chain.Handoff
import Lorenz.Plugin.Chain.Machine
import Lorenz.Plugin.Chain.Usage
import Lorenz.Plugin.Chain.Certificate

/-!
# One source outcome and one instruction trace for both calls

The physical execution receives only initialized memory, argument
words and the host. The source vectors appear in the specification.
-/
namespace Lorenz.Plugin.Chain
open Memory (Words Staged)
open Wasm (Word)

namespace Prepared
variable {c : Chain} (a : Prepared c) (rs : Stream.Readers) (args : List Word)
  (steps cells frames calls : Word)

theorem gateMeter (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) :
    (Memory.gateMeter a.image.gate (initial rs args steps cells frames calls).env).1 =
      some (c.admitted (sizes rs) (allowance steps cells frames)) := by
  rw [Memory.gateMeter_gates,initial_env]
  exact a.gates _ _ _ _ _ _ len (by simpa using count)

theorem dispatch (mem : Words) (host : List Word → Bool) (w : Watch)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers)
    (arity : args.length = c.params)
    (loaded : c.admitted (sizes rs) (allowance steps cells frames) = true →
      Staged a.image.gate mem rs)
    (cover : c.admitted (sizes rs) (allowance steps cells frames) = true →
      w.Covers c a.image rs args) :
    a.image.dispatch (Memory.start rs args steps cells frames calls mem) host w =
      (some (c.run rs args (allowance steps cells frames) calls.toNat host),
       a.image.tally rs args steps cells frames calls) := by
  have init : (Memory.start rs args steps cells frames calls mem).env =
      (initial rs args steps cells frames calls).env := rfl
  simp only [Image.dispatch,Image.tally,run,init,a.gateMeter rs args steps cells frames calls len count]
  cases h : c.admitted (sizes rs) (allowance steps cells frames) with
  | false => rfl
  | true =>
    have size := ((c.admitted_iff _ _).mp h).1
    obtain ⟨r,out,first⟩ := a.front_pass rs args steps cells frames calls mem count arity size (loaded h)
    simp only [a.routing.firstState_eq rs args steps cells frames calls mem count arity,
      first.charged _ (cover h).1,first.flag,a.routing.firstReaders,a.routing.prefixArgs_eq,
      Code.meter_eval,first.logical,Option.getD_some,first.status,first.words,ite_true]
    by_cases bad : (c.first.provider.run (rs.take c.cut) (args.take c.splitAt)).2 = 0
    · simp only [bad,ite_true]
      rfl
    obtain ⟨z,done,last⟩ :=
      a.back_pass rs args steps cells frames calls mem count arity size (loaded h) first
    simp only [ite_eq_right bad,a.routing.lastState_eq rs args steps cells frames calls mem count arity
      out _ first.count,last.charged _ ((cover h).2 bad),last.flag,last.quota,last.finish,
      last.logical,Option.getD_some,last.status]
    rfl

end Prepared
end Lorenz.Plugin.Chain
