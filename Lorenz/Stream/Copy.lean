import Lorenz.Stream.Fold

/-!
# Recognizing a reader copied in order

The visit must emit its own binder. Every visit overwrites that binding,
so the initial environment and scalar arguments cannot affect the words.
-/
namespace Lorenz.Stream
open Scalar Fold

private theorem copy_visit (xs : List Word) (key : String) :
    Implements [xs] key (.seq .skip (.step (.emit (.var key))))
      (fun _ out => out) (fun out x => x :: out) := by
  intro f x k
  change ((f.write key x).sink.push ((f.write key x).env key)).data = x :: f.output ∧ _
  rw [Frame.env_write,ite_eq_left rfl]
  exact ⟨f.sink.push_data x,rfl⟩

/-- Certify the payload of a single scan over the only reader. The source
function still determines the return word and the cost of every pass. -/
def Func.copy? (f : Func) :
    Option (PLift (∀ xs args, (f.run [xs] args).1 = xs)) :=
  match f.readers, h : f.body with
  | [_], .seq .skip (.scan (.each 0 key) (.seq .skip (.step (.emit (.var name))))) =>
    if same : key = name then
      some ⟨by
        intro xs args
        subst name
        have scan := scanned (copy_visit xs key) rfl 0 (f.start [xs] args) 0
        change _ = List.foldl (fun out x => x :: out) ([] : List Word) xs at scan
        rw [← List.foldr_reverse (f := List.cons),List.foldr_cons_nil] at scan
        rw [run,pass,h]
        exact (congrArg List.reverse scan).trans (List.reverse_reverse xs)⟩
    else none
  | _, _ => none

end Lorenz.Stream
