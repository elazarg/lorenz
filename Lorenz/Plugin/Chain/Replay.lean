import Lorenz.Plugin.Pipeline.Replay
import Lorenz.Plugin.Chain.Source
import Lorenz.Proof.Client

/-!
# Binding a two-pass certificate to the client's source graph

The two implementation hints avoid replaying a search in the kernel.
Each supplied lowering must have proved semantics, and the independent
reader checks all submitted bytes against the selected pair.
-/
namespace Lorenz.Plugin.Chain

abbrev Client (src : Named.Source) := src.Program (P := fun _ => Chain) parse
abbrev Strategy := Pipeline.Strategy

/-- The same pipeline certificate, with named slots for a two-pass proof. -/
structure Replay (src : Named.Source) (bytes : ByteArray) (bill : Wasm.Bill) where
  client : Client src
  certificate : Pipeline.Certificate client.parsed.pipeline bytes
  price : certificate.bill = bill

def client? (src : Named.Source) : Option (Client src) :=
  src.program? (P := fun _ => Chain) parse

def check? (c : Chain) (bytes : ByteArray) (bill : Wasm.Bill) (first last : Strategy) :=
  Pipeline.check? c.pipeline bytes bill [first,last]

def replay (src : Named.Source) (bytes : ByteArray) (bill : Wasm.Bill) (first last : Strategy)
    (loaded : (client? src).isSome)
    (accepted : (check? ((client? src).get loaded).parsed bytes bill first last).isSome) :
    Replay src bytes bill :=
  let x := (client? src).get loaded
  let y := (check? x.parsed bytes bill first last).get accepted
  ⟨x,y.val,y.property⟩

open Memory (Access)
open Wasm (Word)

structure Watch where
  first : Access := {}
  last : Access := {}

/-- Give each function the initialized reader prefixes and its own
scratch peak, including stores later discarded by a checkpoint. -/
def watch (c : Chain) (m : Pipeline.Image) (rs : Stream.Readers) (args : List Word) : Watch :=
  let left := rs.take c.cut
  let x := args.take c.splitAt
  let middle := (c.first.provider.run left x).1
  let right := middle :: rs.drop c.cut
  ⟨Memory.regions m.first (sizes left) (c.first.provider.pass left x).1.sink.high,
   Memory.regions m.last (sizes right) (c.last.provider.pass right (args.drop c.splitAt)).1.sink.high⟩

def invokeMeter (m : Pipeline.Image) (bytes : ByteArray) (mem : Memory.Words)
    (lens : List Word) (steps cells frames calls : Word) (args : List Word) (host : List Word → Bool)
    (w : Watch := {}) :=
  Pipeline.invokeMeter m bytes mem lens steps cells frames calls args host [w.first,w.last]

namespace Replay
open Wasm (Word)
variable {src bytes bill} (r : Replay src bytes bill)

abbrev plan : Pipeline.Image := r.certificate.image

def invoke (mem : Memory.Words) (lens : List Word) (steps cells frames calls : Word)
    (args : List Word) (host : List Word → Bool) (w : Watch := {}) : Option Outcome :=
  (invokeMeter r.plan bytes mem lens steps cells frames calls args host w).1

private theorem form (c : Chain) (g : Plan) (d : c.pipeline.Lowered) :
    ∃ x y, d.route g (Pipeline.Slots.start g) c.pipeline.buffers = .more x (.last y) := by
  cases d with
  | more a rest =>
    cases rest
    exact ⟨_,_,rfl⟩

private theorem covers (rs : Stream.Readers) (args : List Word) :
    let c := r.client.parsed
    let w := c.watch r.plan rs args
    let regions := c.pipeline.regions r.plan.route rs args
    Pipeline.permits regions [{},{}] ∧ Pipeline.permits regions [w.first,w.last] := by
  obtain ⟨x,y,h⟩ := form _ r.certificate.gate r.certificate.code
  change r.plan.route = _ at h
  simp only [watch,Pipeline.Image.first,Pipeline.Image.last,h,Pipeline.Route.start,
    Pipeline.Route.finish,pipeline,Pipeline.regions,cut,splitAt,Pipeline.permits]
  split
  · exact ⟨⟨Memory.default_covers ..,trivial⟩,⟨Memory.regions_cover ..,trivial⟩⟩
  · exact ⟨⟨Memory.default_covers ..,Memory.default_covers ..,trivial⟩,
      ⟨Memory.regions_cover ..,Memory.regions_cover ..,trivial⟩⟩

/-- The checked deployment has an exact module bill. Each invocation
also has a (usually much smaller) bound computed from the input lengths. -/
theorem metered (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = r.client.parsed.readers)
    (arity : args.length = r.client.parsed.params)
    (loaded : r.client.parsed.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged r.plan.gate mem rs) :
    let fee := r.plan.tally rs args steps cells frames calls
    let expected :=
      (some (r.client.parsed.run rs args (allowance steps cells frames) calls.toNat host),fee)
    let go := fun mask => invokeMeter r.plan bytes mem ((sizes rs).map (BitVec.ofNat 32))
      steps cells frames calls args host mask
    go {} = expected ∧ go (r.client.parsed.watch r.plan rs args) = expected ∧
      fee.Le (r.certificate.boundAt (sizes rs)) ∧
      (r.certificate.boundAt (sizes rs)).Le bill.toCost := by
  have stage : r.client.parsed.pipeline.admitted (sizes rs) args (allowance steps cells frames) = true →
      Memory.Staged r.plan.gate mem rs := by
    rw [pipeline,Pipeline.admitted_two]
    exact loaded
  have go := r.certificate.dispatch rs args steps cells frames calls mem host
  have cap := r.certificate.boundAt_le (sizes rs)
  have paid : r.certificate.bound = bill.toCost := congrArg Wasm.Bill.toCost r.price
  rw [paid] at cap
  simp only [invokeMeter,Pipeline.invokeMeter,plan,r.certificate.decoded,Memory.fromWords_start]
  rw [← Pipeline.run_two]
  exact ⟨go _ len count arity stage (fun _ => (r.covers rs args).1),
    go _ len count arity stage (fun _ => (r.covers rs args).2),
    r.certificate.tally_le rs args steps cells frames calls len count arity [] (.inl rfl),cap⟩

/-- A single external array begins at zero. A denial can be replayed
without any staging premise. The second stage sees only the retained
intermediate, even if the caller supplied more data on an earlier call. -/
theorem execute_single {funded : Prop} {expected : Outcome} {guarded : Watch}
    (xs : List Word) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (count : r.client.parsed.readers = 1) (arity : r.client.parsed.params = args.length)
    (gate : r.client.parsed.admitted [xs.length] (allowance steps cells frames) = true ↔ funded)
    (ran : r.client.parsed.run [xs] args (allowance steps cells frames) calls.toNat host = expected)
    (watched : r.client.parsed.watch r.plan [xs] args = guarded)
    (loaded : funded → Memory.Contains mem 0 xs) :
    let fee := r.plan.tally [xs] args steps cells frames calls
    let go := fun w => invokeMeter r.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls args host w
    let cap := r.certificate.boundAt [xs.length]
    go {} = (some expected,fee) ∧ go guarded = (some expected,fee) ∧
      fee.Le cap ∧ cap.Le bill.toCost := by
  have proof := r.metered [xs] args steps cells frames calls mem host
    (by simpa [span,sizes]) count.symm arity.symm (by
      intro yes i hi
      change i < r.client.parsed.readers at hi
      rw [count] at hi
      have zero : i = 0 := by omega
      subst i
      simpa [plan,Pipeline.Prepared.image,Pipeline.Prepared.gate,Plan.base,Stream.readAt] using loaded (gate.mp yes))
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
    go {} = (some expected,fee) ∧
      go (r.client.parsed.watch r.plan [xs,ys] args) = (some expected,fee) ∧
      fee.Le cap ∧ cap.Le bill.toCost

theorem execute_pair {stride : Nat} {funded : Prop} {expected : Outcome}
    (xs ys : List Word) (args : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : xs.length < 2^32) (p : ys.length < 2^32)
    (count : r.client.parsed.readers = 2) (arity : r.client.parsed.params = args.length)
    (limit : r.client.parsed.limit = stride) (uniform : r.client.parsed.caps = [])
    (gate : r.client.parsed.admitted [xs.length,ys.length] (allowance steps cells frames) = true ↔ funded)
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
end Lorenz.Plugin.Chain
