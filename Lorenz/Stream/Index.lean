import Lorenz.Stream.Model

/-! Cache the arrays used by indexed probes in a single stream pass. -/
namespace Lorenz.Stream
open Scalar (Word)

/-- Read any initialized word directly. The specification covers empty
and missing readers and out-of-bounds indices as well. -/
structure Index (rs : Readers) where
  get : Nat → Nat → Option Word
  spec : get = (fun i k => (readAt rs i)[k]?)

/-- Bind `cached rs` once per pass. The first probe prepares a directory
of readers. Each reader becomes an array on its first probe. -/
def cached (rs : Readers) : Index rs where
  get :=
    let tables : Thunk (Array (Thunk (Array Word))) :=
      Thunk.mk fun _ => rs.toArray.map fun xs => Thunk.mk fun _ => xs.toArray
    fun i j => tables.get[i]?.bind fun row => row.get[j]?
  spec := by
    funext i k
    simp only [Thunk.get, Array.getElem?_map, List.getElem?_toArray, readAt]
    cases rs[i]? <;> simp

@[macro_inline] def Index.choose {rs : Readers} (cache : Index rs) (g : Test) :
    Frame → Sum Frame Frame :=
  match g with
  | .probe i e key => fun f =>
    match cache.get i (e.eval f.env).toNat with
    | some v => .inl (f.write key v)
    | none => .inr f
  | _ => fun f => g.choose rs f

theorem Index.choose_eq {rs : Readers} (cache : Index rs) (g : Test) (f : Frame) :
    cache.choose g f = g.choose rs f := by
  cases g with
  | probe i e key =>
    simp only [choose, cache.spec, Test.choose]
    cases (readAt rs i)[(e.eval f.env).toNat]? <;> rfl
  | _ => rfl

end Lorenz.Stream
