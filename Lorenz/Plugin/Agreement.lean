import Lorenz.Plugin.Publication

/-!
# Replacing a stage without changing what it offers

A stage may change its work, its scratch layout and even its private
validity word. The caller sees whether it offers a list, and if so which
list. A complete plugin also has an admission gate. Comparing the two
separately lets a private stage run behind a fixed client budget.
-/
namespace Lorenz.Plugin
open Scalar

/-- The caller supplies the declared numbers of arrays and words. -/
structure Service where
  readers : Nat
  params : Nat
  offer : Stream.Readers → List Word → Option (List Word)

def Entry.service (e : Entry) : Service :=
  ⟨e.provider.readers.length,e.provider.params.length,e.offer⟩

structure Service.Same (a b : Service) : Prop where
  readers : a.readers = b.readers
  params : a.params = b.params
  offer : ∀ (rs : Stream.Readers) (args : List Word), rs.length = a.readers → args.length = a.params →
    a.offer rs args = b.offer rs args

theorem Service.Same.trans {a b c : Service} (ab : a.Same b) (bc : b.Same c) : a.Same c :=
  ⟨ab.readers.trans bc.readers, ab.params.trans bc.params, fun rs args n k =>
    (ab.offer rs args n k).trans (bc.offer rs args (n.trans ab.readers) (k.trans ab.params))⟩

/-- Agreement under every allowance, including a completely unfunded call.
The equality on offers is independent of the admission thresholds. -/
structure Agreement (a b : Service) (ga gb : List Nat → Budget → Bool) : Prop
    extends a.Same b where
  gates : ∀ ns budget, ga ns budget = gb ns budget

theorem Agreement.trans {a b c : Service} {ga gb gc} (ab : Agreement a b ga gb)
    (bc : Agreement b c gb gc) : Agreement a c ga gc :=
  ⟨ab.toSame.trans bc.toSame,fun ns t => (ab.gates ns t).trans (bc.gates ns t)⟩

abbrev Entry.Agrees (a b : Entry) := Agreement a.service b.service a.admitted b.admitted

theorem Entry.Agrees.run {a b : Entry} (h : a.Agrees b) (rs : Stream.Readers)
    (args : List Word) (budget : Budget) (calls : Nat) (host : List Word → Bool)
    (n : rs.length = a.provider.readers.length) (m : args.length = a.provider.params.length) :
    a.run rs args budget calls host = b.run rs args budget calls host := by
  exact (agree_iff a b rs args budget).mpr ⟨h.gates _ _,fun _ => h.offer rs args n m⟩ calls host

end Lorenz.Plugin
