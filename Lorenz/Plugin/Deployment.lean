import Lorenz.Plugin.Certificate
import Lorenz.Plugin.Memory

/-!
# From submitted bytes and initialized memory to one host decision

All control, counters and offsets use the supported instruction grammar.
The host sees only the slice specified in the call. It may choose either
reply. Its own effects and work are external to the guest.
-/
namespace Lorenz.Plugin
open Wasm (Word)

namespace Memory

def finish (p : Plan) (m : Machine) (host : List Word → Bool) : Outcome :=
  if m.env p.result = 0 then ⟨1,none⟩
  else if (m.env 4).toNat = 0 then ⟨2,none⟩
  else
    let offset := BitVec.ofNat 32 (4 * p.limit)
    let payload := slice m.mem (offset.toNat / 4) (m.env p.slots).toNat
    ⟨if host payload then 4 else 3,some payload⟩

/-- The guest receives an i32 length and a linear memory. It has no
separate reference to the source input or its list representation. -/
def invoke (p : Plan) (bytes : ByteArray) (mem : Words) (n steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (access : Access := {}) : Option Outcome := do
  let .ok () := read p bytes | none
  let m : Machine := ⟨Scalar.values ([n,steps,cells,frames,calls] ++ args),mem⟩
  if ← p.gates m.env then
    return finish p (← run p m access) host
  else return ⟨0,none⟩

end Memory

namespace Certificate
variable {e : Entry} {bytes : ByteArray} (c : Certificate e bytes)
    (xs args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)

/-- A permitted access mask can trap on *every* read past initialized
input and every write outside the output actually produced, including
accesses that would have been invisible in the final memory. -/
theorem deployed (len : xs.length < 2^32) (arity : args.length = e.provider.params.length)
    (loaded : e.admitted xs.length (allowance steps cells frames) = true → Memory.Contains mem 0 xs) :
    let used := (e.provider.run [xs] args).1.length
    let expected := some (e.run xs args (allowance steps cells frames) calls.toNat host)
    let run := fun a => Memory.invoke c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args host a
    run {} = expected ∧ run (Memory.regions c.plan xs.length used) = expected := by
  let start := Memory.start xs args steps cells frames calls mem
  let budget := allowance steps cells frames
  have run (a : Memory.Access) :
      Memory.invoke c.plan bytes mem (BitVec.ofNat 32 xs.length) steps cells frames calls args host a =
      (if e.admitted xs.length budget then
        (Memory.run c.plan start a).bind (fun m => some (Memory.finish c.plan m host))
       else some ⟨0,none⟩) := by
    rw [Memory.invoke, c.decoded, ← initial_env]
    change (c.plan.gates (initial xs args steps cells frames calls).env).bind _ = _
    rw [c.gates xs args steps cells frames calls len]
    unfold budget
    cases e.admitted xs.length (allowance steps cells frames) <;> rfl
  dsimp only
  rw [run,run,← c.correct xs args steps cells frames calls host len arity]
  simp only [Plan.execute,c.gates xs args steps cells frames calls len,bind,Option.bind_some,budget]
  split
  · rename_i permit
    obtain ⟨r,pass,output,_,cost⟩ := c.pass xs args steps cells frames calls arity
    have size := ((e.admitted_iff _ _).mp permit).1
    obtain ⟨out,exec,agree,flag,quota,payload⟩ :=
      Memory.prepared_sound c.toPrepared xs args steps cells frames calls mem arity size
        (loaded permit) pass cost
    have checked := agree.checked
    have n : ((Memory.start xs args steps cells frames calls mem).env 0).toNat = xs.length := by
      simp only [Memory.start,initial_env]
      change (BitVec.ofNat 32 xs.length).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt len]
    rw [n] at checked
    have result : Memory.finish c.plan out host = c.plan.finish r calls host := by
      simp only [Memory.finish,Plan.finish,flag,quota,payload]
    rw [← output,List.length_reverse,pass]
    simp only [start,exec,checked,result,Option.bind_some,pure,and_self]
  · exact ⟨rfl,rfl⟩

end Certificate
end Lorenz.Plugin
