import Lorenz.Stream.Fusion.Visit

/-! Relate a forward reader scan to the validation schedule.
The position is the unconsumed input. -/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)
namespace Rule

variable (r : Rule)

def pass {ι : Type} (rs : Readers) (start : Frame) (m : Mode)
    (advance : ι → ι) (read : ι → List Word) (n : Nat) (i : ι) :=
  Validation.pass advance (fun p => r.bad start (read p)) (fun p => r.update rs (read p)) m n i

def Runs {ι : Type} (rs : Readers) (p : Mode → Block)
    (advance : ι → ι) (read : ι → List Word) (n : Nat) (i : ι) : Prop :=
  ∀ (m : Mode) (start f : Frame) v acc, f.stopped = false →
    r.Tracks start v acc f.env f.sink →
    let t := exec rs (p m) f
    let a := r.pass rs start m advance read n i (v,acc)
    r.Tracks start a.1 a.2 t.env t.sink ∧ t.stopped = false

private def head (xs : List Word) := [xs.headD 0]

def words (e : Expr) (i : Nat) (x y : String) (m : Mode) : Block :=
  .scan (.each i (if m = .check then x else y)) (r.body e m)

variable (rs : Readers) (start : Frame) (m : Mode)

private def consume (s : Bool × Frame) (x : Word) : (Bool × Frame) × Bool :=
  let step := r.tick rs start m List.tail head ⟨[x],s.1,s.2⟩
  ((step.1.valid,step.1.value),step.2)

private theorem traverse (s : Bool × Frame) (xs : List Word) :
    foldUntil (r.consume rs start m) s xs =
      r.pass rs start m List.tail head xs.length xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [foldUntil,consume,pass,Validation.pass,List.length_cons,repeatUntil,
      tick,Validation.step,head,List.headD_cons,List.tail_cons]
    by_cases test : r.bad start [x] = true
    · by_cases phase : m = .process
      · subst m
        simp only [ne_eq,not_true_eq_false,false_and,ite_false,Bool.false_eq_true,
          show Mode.process ≠ .check by decide]
        exact ih (s.1,r.update rs [x] s.2)
      · simp [phase,test]
    · simp only [test,and_false,ite_false,Bool.false_eq_true]
      exact ih (s.1,if m = .check then s.2 else r.update rs [x] s.2)

variable {r} {e : Expr}

theorem Evidence.words (proof : r.Evidence e) (i : Nat) {x y : String}
    (left : r.checked = [x]) (right : r.fields = [y]) :
    let xs := readAt rs i
    r.Runs rs (r.words e i x y) List.tail head xs.length xs := by
  intro xs m start f v acc live init
  let inv := fun (env : Env) (s : Sink) (a : Bool × Frame) => r.Tracks start a.1 a.2 env s
  have law : ImplementsUntil rs (if m = .check then x else y) (r.body e m) inv
      (r.consume rs start m) := by
    rintro g ⟨b,a⟩ w k active inSync
    rw [exec_eq]
    have step := proof.transfer rs m List.tail head ⟨[w],b,a⟩ (start := start) (f := g)
      inSync active
    have fields : r.keys m = [if m = .check then x else y] := by
      unfold keys
      split <;> simp_all
    simp only [visit,fields,head,List.headD_cons,List.length_cons,List.length_nil,
      show r.checked.length = 1 by rw [left]; rfl,ite_true,loadFields] at step
    exact step
  have out := scannedUntil law i f 0 (a := (v,acc)) live init
  rw [traverse] at out
  exact ⟨out.1,out.2.2⟩

end Rule
end Lorenz.Stream.Fusion
