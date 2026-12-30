import Lorenz.Stream.Transducer
import Lorenz.Loan.Transition

/-!
# Relating two scans of the same word array

Compare initial states on equal arguments. The induction step compares
one optional output and the state used by later visits. Finally compare
the two validity tests on related states, including after zero visits.
-/
namespace Lorenz.Stream.Transducer
open Scalar
open Loan (Edit)

private def values? (a b : Edit) (pa pb ra rb : List String) :
    Option (PLift (∀ x y : Env, pa.map x = pb.map y →
      ra.map (a.apply x) = rb.map (b.apply y))) := do
  let law ← a.sameOutputs? b pa pb (ra.map Expr.var) (rb.map Expr.var)
  return ⟨fun x y h => by
    have eq := law.down x y h
    rw [List.map_map,List.map_map] at eq
    exact eq⟩

private theorem restore (ks : List String) (normal : ∀ x ∈ ks, Event.normal x)
    (old now : Env) : ks.map (Event.restored old now) = ks.map now :=
  List.map_congr_left (fun x h => by simp [Event.restored,normal x h])

private theorem enter (ks : List String) (key : String) (fresh : key ∉ ks) (s : Env) (w : Word) :
    (key :: ks).map (put s key w) = w :: ks.map s := by
  rw [List.map_cons, List.cons.injEq]
  refine ⟨by simp [put],List.map_congr_left ?_⟩
  intro x mem
  have ne : x ≠ key := fun eq => fresh (eq ▸ mem)
  simp [put,ne]

variable {f g : Func} (a : Scan f) (b : Scan g)

private def slots (p : Scan f) := Event.present :: Event.value :: p.carried

private def Related (s t : Event.State) :=
  a.carried.map s.1 = b.carried.map t.1 ∧ s.2 = t.2

private def one? : Option (PLift (∀ s t w, Related a b s t →
    Related a b (a.visit.step a.key s w) (b.visit.step b.key t w))) := do
  let law ← values? a.visit.edit b.visit.edit (a.key :: a.carried) (b.key :: b.carried)
    (slots a) (slots b)
  if ha : a.key ∉ a.carried ∧ ∀ x ∈ a.carried, Event.normal x then
    if hb : b.key ∉ b.carried ∧ ∀ x ∈ b.carried, Event.normal x then
      return ⟨by
        intro s t w h
        have inv := law.down (put s.1 a.key w) (put t.1 b.key w)
          (by rw [enter _ _ ha.1,enter _ _ hb.1,h.1])
        simp only [slots,List.map_cons,List.cons.injEq] at inv
        simp only [Related,Event.Visit.step,restore _ ha.2,restore _ hb.2,Event.emitted,
          inv.1,inv.2.1,inv.2.2,h.2,and_self]⟩
    else none
  else none

private theorem scan (rel : ∀ s t w, Related a b s t →
    Related a b (a.visit.step a.key s w) (b.visit.step b.key t w))
    (xs : List Word) (s t : Event.State) (h : Related a b s t) :
    Related a b (xs.foldl (a.visit.step a.key) s) (xs.foldl (b.visit.step b.key) t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons w xs ih => exact ih _ _ (rel s t w h)

/-- Every paired input word preserves the relation. No enumeration of
possible register values or of input lengths is needed. -/
def Scan.same? : Option (PLift (∀ xs args, args.length = f.params.length →
    f.run [xs] args = g.run [xs] args)) := do
  if arity : f.params.length = g.params.length then
    let start ← values? a.init b.init a.keys b.keys a.carried b.carried
    let step ← one? a b
    let finish ← Edit.sameOutputs? .skip .skip a.carried b.carried [a.result] [b.result]
    return ⟨by
      intro xs args n
      rw [a.run,b.run]
      let s : Event.State := (a.init.apply (f.start [xs] args).env,[])
      let t : Event.State := (b.init.apply (g.start [xs] args).env,[])
      have eq : Related a b s t :=
        ⟨start.down _ _ ((a.start xs args n).trans (b.start xs args (n.trans arity)).symm),rfl⟩
      have endState := scan a b step.down xs s t eq
      have result := finish.down _ _ endState.1
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,Edit.apply] at result
      exact Prod.ext (congrArg List.reverse endState.2) result⟩
  else none

end Lorenz.Stream.Transducer
