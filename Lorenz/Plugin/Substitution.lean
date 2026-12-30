import Lorenz.Plugin.Agreement
import Lorenz.Plugin.Chain.Deployed
import Lorenz.Plugin.Pipeline.Deployed
import Lorenz.Plugin.Pipeline.Compare

/-!
# Agreement survives separate compilation

Each certificate checks its own layout and target costs. Staging the
same logical request in two memories suffices. Denial needs no staging.
The conclusion concerns the returned status and host interaction.
-/
namespace Lorenz.Plugin
open Wasm (Word)

variable {left right : ByteArray}

theorem Entry.Agrees.deployed {a b : Entry} (same : a.Agrees b)
    (x : Certificate a left) (y : Certificate b right)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (m n : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = a.provider.readers.length)
    (arity : args.length = a.provider.params.length)
    (loaded : a.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged x.plan m rs ∧ Memory.Staged y.plan n rs) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    Memory.invoke x.plan left m lens steps cells frames calls args host {} =
      Memory.invoke y.plan right n lens steps cells frames calls args host {} := by
  have before := (x.deployed rs args steps cells frames calls m host len count arity
    (fun h => (loaded h).1)).1
  have after := (y.deployed rs args steps cells frames calls n host len
    (count.trans same.readers) (arity.trans same.params)
    (fun h => (loaded ((same.gates _ _).trans h)).2)).1
  exact before.trans ((congrArg some (same.run rs args _ calls.toNat host count arity)).trans
    after.symm)

theorem Chain.Agrees.deployed {a b : Chain} (same : a.Agrees b)
    (x : a.Certificate left) (y : b.Certificate right)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (m n : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = a.readers)
    (arity : args.length = a.params)
    (loaded : a.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged x.image.gate m rs ∧ Memory.Staged y.image.gate n rs) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    (invokeMeter x.image left m lens steps cells frames calls args host {}).1 =
      (invokeMeter y.image right n lens steps cells frames calls args host {}).1 := by
  have before := (x.deployed rs args steps cells frames calls len count arity m host
    (fun h => (loaded h).1)).1
  have after := (y.deployed rs args steps cells frames calls len
    (count.trans same.readers) (arity.trans same.params) n host
    (fun h => (loaded ((same.gates _ _).trans h)).2)).1
  exact (congrArg Prod.fst before).trans
    ((congrArg some (same.run rs args _ calls.toNat host count arity)).trans
      (congrArg Prod.fst after).symm)

theorem Pipeline.Agrees.deployed {a b : Pipeline} (same : a.Agrees b)
    (x : a.Certificate left) (y : b.Certificate right)
    (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (m n : Memory.Words) (host : List Word → Bool)
    (len : span (sizes rs) < 2^32) (count : rs.length = a.readers)
    (arity : args.length = a.params)
    (loaded : a.admitted (sizes rs) (allowance steps cells frames) = true →
      Memory.Staged x.image.gate m rs ∧ Memory.Staged y.image.gate n rs) :
    let lens := (sizes rs).map (BitVec.ofNat 32)
    (invokeMeter x.image left m lens steps cells frames calls args host []).1 =
      (invokeMeter y.image right n lens steps cells frames calls args host []).1 := by
  have before := (x.deployed rs args steps cells frames calls len count arity m host
    (fun h => (loaded h).1)).1
  have after := (y.deployed rs args steps cells frames calls len
    (count.trans same.readers) (arity.trans same.params) n host
    (fun h => (loaded ((same.gates _ _).trans h)).2)).1
  exact (congrArg Prod.fst before).trans
    ((congrArg some (same.run rs args _ calls.toNat host count arity)).trans
      (congrArg Prod.fst after).symm)

end Lorenz.Plugin
