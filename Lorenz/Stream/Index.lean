import Lorenz.Stream.Model

/-! Share each immutable reader between probes and loans for one pass. -/
namespace Lorenz.Stream
open Scalar (Word)

structure Index (rs : Readers) where
  row : Nat → Array Word
  row_eq : ∀ i, row i = (readAt rs i).toArray

/-- The first use prepares the reader directory. Probing a reader or
lending it to a provider forces only that reader's array. -/
def cached (rs : Readers) : Index rs where
  row :=
    let tables : Thunk (Array (Thunk (Array Word))) :=
      Thunk.mk fun _ => rs.toArray.map fun xs => Thunk.mk fun _ => xs.toArray
    fun i => match tables.get[i]? with
      | some xs => xs.get
      | none => #[]
  row_eq i := by
    simp only [Thunk.get, Array.getElem?_map, List.getElem?_toArray, readAt]
    cases rs[i]? <;> rfl

def Index.get {rs : Readers} (cache : Index rs) (i k : Nat) := (cache.row i)[k]?

theorem Index.spec {rs : Readers} (cache : Index rs) :
    cache.get = (fun i k => (readAt rs i)[k]?) := by
  funext i k
  simp only [get, cache.row_eq, List.getElem?_toArray]

/-- Only the returned word crosses the provider's lexical boundary.
Store the destination alongside the closure so the thunk computes the
program before the first application and shares it across visits. -/
structure ReadCall.Prepared where
  dest : String
  result : Scalar.Env → Word

def ReadCall.Prepared.apply (p : Prepared) (f : Frame) := f.write p.dest (p.result f.env)

/-- Compile the provider once with the actual target size. Every call
gets fresh locals and shares the same immutable vector. -/
private def provider (c : ReadCall) {n : Nat} (buf : Vector Word n) : ReadCall.Prepared :=
  let program := c.func.body.compileFor n fun
    | .target => n
    | .reader _ => 0
  ⟨c.dest, fun env =>
    let scope := Loan.Scope.start c.func.target n [] c.func.params (c.args.run env).1
    (program.run Loan.sem ⟨scope, buf⟩ 0).1.result⟩

/-- A skipped or unaffordable call need not force the reader or prepare
the provider. The cached array carries its size. -/
def Index.call {rs : Readers} (cache : Index rs) (c : ReadCall) : Thunk ReadCall.Prepared :=
  Thunk.mk fun _ =>
    let xs := cache.row c.reader
    provider c (n := xs.size) ⟨xs, rfl⟩

private theorem provider_eq (c : ReadCall) (rs : Readers) {n : Nat} (buf : Vector Word n)
    (eq : buf.toArray = (readAt rs c.reader).toArray) (f : Frame) :
    (provider c buf).apply f = c.apply rs f := by
  have size : n = (readAt rs c.reader).length := by
    rw [← buf.size_toArray, eq, List.size_toArray]
  subst n
  have same : buf = ⟨(readAt rs c.reader).toArray, List.size_toArray⟩ :=
    Vector.toArray_inj.mp eq
  have sizes : (c.func.initial (readAt rs c.reader) [] (c.args.run f.env).1).size =
      fun | .target => (readAt rs c.reader).length | .reader _ => 0 := by
    funext src
    cases src <;> simp [Loan.State.size, Loan.Func.initial, Loan.Scope.start]
    rfl
  simp only [provider, same, ReadCall.Prepared.apply, ReadCall.apply, Loan.Func.run,
    Loan.Func.execute, sizes]
  simp only [Loan.Func.initial, List.map_nil, List.zip_nil_right]

theorem Index.call_eq {rs : Readers} (cache : Index rs) (c : ReadCall) (f : Frame) :
    (cache.call c).get.apply f = c.apply rs f :=
  provider_eq c rs _ (cache.row_eq c.reader) f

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
