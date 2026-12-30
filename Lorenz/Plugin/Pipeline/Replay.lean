import Lorenz.Plugin.Pipeline.Deployed
import Lorenz.Plugin.Pipeline.Source
import Lorenz.Proof.Client

/-!
# Binding a pipeline certificate to the client's source graph

The implementation hints avoid replaying a search in the kernel.
Each supplied lowering must have proved semantics, and the independent
reader checks all submitted bytes against the selected helpers.
-/
namespace Lorenz.Plugin.Pipeline

abbrev Client (src : Named.Source) := src.Program (P := fun _ => Pipeline) parse
abbrev Strategy := (e : Entry) → Except String (Plugin.Prepared e)

structure Replay (src : Named.Source) (bytes : ByteArray) (bill : Wasm.Bill) where
  client : Client src
  certificate : Certificate client.parsed bytes
  price : certificate.bill = bill

def client? (src : Named.Source) : Option (Client src) :=
  src.program? (P := fun _ => Pipeline) parse

/-- The number of hints has to match the number of private calls. -/
def lowerUsing : (c : Pipeline) → List Strategy → Option (Lowered c)
  | .last e, [f] => (f e).toOption.map Lowered.last
  | .more e t, f :: rest => do
    return .more (← (f e).toOption) (← lowerUsing t rest)
  | _, _ => none

def check? (c : Pipeline) (bytes : ByteArray) (bill : Wasm.Bill) (hints : List Strategy) :
    Option {x : Certificate c bytes // x.bill = bill} := do
  let code ← lowerUsing c hints
  let tryGate := fun pr => do
    let p ← (prepareWith pr code).toOption
    let x ← (certify p bytes).toOption
    if h : x.bill = bill then return (⟨x,h⟩ : {x : Certificate c bytes // x.bill = bill}) else none
  tryGate (pricing c false) <|> tryGate (pricing c true) <|>
    tryGate {pricing c true with delay := false}

def replay (src : Named.Source) (bytes : ByteArray) (bill : Wasm.Bill) (hints : List Strategy)
    (loaded : (client? src).isSome)
    (accepted : (check? ((client? src).get loaded).parsed bytes bill hints).isSome) :
    Replay src bytes bill :=
  let x := (client? src).get loaded
  let y := (check? x.parsed bytes bill hints).get accepted
  ⟨x,y.val,y.property⟩

namespace Replay
open Wasm (Word)
variable {src bytes bill} (r : Replay src bytes bill)

abbrev plan : Image := r.certificate.image

def invoke (mem : Memory.Words) (lens : List Word) (steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (w : Watch := []) : Option Outcome :=
  (invokeMeter r.plan bytes mem lens steps cells frames calls args host w).1

/-- The checked deployment has an exact module bill. Each invocation
also has a (usually much smaller) bound computed from the input lengths. -/
theorem metered (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.client.parsed.readers)
    (arity : args.length = r.client.parsed.params)
    (loaded : r.client.parsed.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged r.plan.gate mem rs) :
    let fee := r.plan.tally rs args steps cells frames calls
    let expected :=
      (some (r.client.parsed.run rs args (allowance steps cells frames) calls.toNat host),fee)
    let go := fun mask => invokeMeter r.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host mask
    go [] = expected ∧ go (r.client.parsed.watch r.plan rs args) = expected ∧
      fee.Le (r.certificate.boundAt (sizes rs)) ∧
      (r.certificate.boundAt (sizes rs)).Le bill.toCost := by
  have h := r.certificate.deployed rs args steps cells frames calls len count arity mem host loaded
  rw [r.price] at h
  exact h

/-- A single external array begins at zero. A denial can be replayed
without any staging premise. Each stage sees only the retained
intermediate, even if the caller supplied more data on an earlier call. -/
theorem execute_single {funded : Prop} {expected : Outcome} {guarded : Watch}
    (xs : List Word) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (count : r.client.parsed.readers = 1) (arity : r.client.parsed.params = args.length)
    (gate : r.client.parsed.admitted [xs.length] args (allowance steps cells frames) = true ↔ funded)
    (ran : r.client.parsed.run [xs] args (allowance steps cells frames) calls.toNat host = expected)
    (watched : r.client.parsed.watch r.plan [xs] args = guarded)
    (loaded : funded → Memory.Contains mem 0 xs) :
    let fee := r.plan.tally [xs] args steps cells frames calls
    let go := fun w => invokeMeter r.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls args host w
    let cap := r.certificate.boundAt [xs.length]
    go [] = (some expected,fee) ∧ go guarded = (some expected,fee) ∧
      fee.Le cap ∧ cap.Le bill.toCost := by
  have proof := r.metered [xs] args steps cells frames calls mem host
    (by simpa [span,sizes]) count.symm arity.symm (by
      intro yes i hi
      change i < r.client.parsed.readers at hi
      rw [count] at hi
      have zero : i = 0 := by omega
      subst i
      simpa [plan,Prepared.image,Prepared.gate,Plan.base,Stream.readAt] using loaded (gate.mp yes))
  rw [ran,watched] at proof
  exact proof

/-- Observable contract of a deployment on two external arrays. The
unrestricted and access-checked runs have the same outcome and charge. -/
structure Executes (xs ys : List Word) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool) (expected : Outcome) : Prop where
  plain : r.invoke mem [BitVec.ofNat 32 xs.length,BitVec.ofNat 32 ys.length]
    steps cells frames calls args host = some expected
  metered :
    let fee := r.plan.tally [xs,ys] args steps cells frames calls
    let go := fun mask => invokeMeter r.plan bytes mem
      [BitVec.ofNat 32 xs.length,BitVec.ofNat 32 ys.length] steps cells frames calls args host mask
    let cap := r.certificate.boundAt [xs.length,ys.length]
    go [] = (some expected,fee) ∧
      go (r.client.parsed.watch r.plan [xs,ys] args) = (some expected,fee) ∧
      fee.Le cap ∧ cap.Le bill.toCost

theorem execute_pair {stride : Nat} {funded : Prop} {expected : Outcome}
    (xs ys : List Word) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : xs.length < 2^32) (p : ys.length < 2^32)
    (count : r.client.parsed.readers = 2) (arity : r.client.parsed.params = args.length)
    (limit : r.client.parsed.limit = stride) (uniform : r.client.parsed.caps = [])
    (gate : r.client.parsed.admitted [xs.length,ys.length] args (allowance steps cells frames) = true ↔ funded)
    (ran : r.client.parsed.run [xs,ys] args (allowance steps cells frames) calls.toNat host = expected)
    (loaded : funded → Memory.Contains mem 0 xs ∧ Memory.Contains mem stride ys) :
    r.Executes xs ys args steps cells frames calls mem host expected := by
  have proof := r.metered [xs,ys] args steps cells frames calls mem host
    (by simp [sizes,span]; omega) count.symm arity.symm (by
      intro yes
      obtain ⟨x,y⟩ := loaded (gate.mp yes)
      exact Memory.staged_pair count limit rfl uniform x y)
  rw [ran] at proof
  exact ⟨congrArg Prod.fst proof.1,proof⟩

end Replay
end Lorenz.Plugin.Pipeline
