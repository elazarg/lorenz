import Lorenz.Loan.Program
import Lorenz.Stream.Model

/-! The loan and stream initial environments both bind the word arguments
and array lengths. Distinct names make the hash map's last binding agree
with the association list's first binding. -/
namespace Lorenz.Loan.Func
open Scalar

private theorem lookup_fold (vars : List (String × Word)) (key : String)
    (unique : (vars.map Prod.fst).Nodup) (m : Std.HashMap String Word) :
    (vars.foldl (fun env p => env.insert p.1 p.2) m).getD key 0 =
      (vars.lookup key).getD (m.getD key 0) := by
  induction vars generalizing m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,v⟩ := p
    rw [List.map_cons,List.nodup_cons] at unique
    rw [List.foldl_cons,ih unique.2,Std.HashMap.getD_insert,List.lookup_cons]
    by_cases same : key = x
    · subst x
      have miss : ps.lookup key = none := by
        apply List.lookup_eq_none_iff.mpr
        intro q mem
        exact bne_iff_ne.mpr (fun eq => unique.1 (List.mem_map.mpr ⟨q,mem,eq.symm⟩))
      simp [miss]
    · simp [beq_eq_false_iff_ne.mpr same,Ne.symm same]

private theorem initial_vars (f : Func) (xs args : List Word) (rs : Stream.Readers) :
    (f.initial xs rs args).locals =
      (Stream.Frame.start (f.target :: f.readers) f.params (xs :: rs) args).vars.foldl
        (fun (m : Std.HashMap String Word) p => m.insert p.1 p.2) {} := by
  simp [initial, Scope.start, Stream.Frame.start, List.foldl_append, List.foldl_map,
    List.zip_map_right, Subarray.size_eq, Array.toSubarray, Subarray.start, Subarray.stop]

private theorem zip_keys {α : Type} (keys : List String) (values : List α) :
    (keys.zip values).map Prod.fst = keys.take values.length := by
  induction keys generalizing values with
  | nil => simp
  | cons x xs ih => cases values <;> simp [ih]

/-- Only the supplied readers contribute length bindings. The two
initializers also agree for partially supplied word arguments. -/
theorem start_env_readers (f : Func) (xs : List Word) (rs : Stream.Readers) (args : List Word)
    (nodup : ((f.target :: f.readers.take rs.length).map (fun x => "len(" ++ x ++ ")") ++
      f.params).Nodup) :
    (f.initial xs rs args).env =
      (Stream.Frame.start (f.target :: f.readers) f.params (xs :: rs) args).env := by
  let frame := Stream.Frame.start (f.target :: f.readers) f.params (xs :: rs) args
  have unique : (frame.vars.map Prod.fst).Nodup := by
    simp only [frame, Stream.Frame.start, List.map_append, zip_keys]
    have short := nodup.sublist
      ((List.Sublist.refl _).append (List.take_sublist args.length f.params))
    have h := List.perm_append_comm.nodup short
    rw [← List.take_succ_cons, ← List.length_cons (a := xs),
      ← zip_keys (f.target :: f.readers) (xs :: rs)] at h
    simpa only [List.map_map,Function.comp_def] using h
  funext key
  rw [State.env, initial_vars, lookup_fold _ _ unique, Std.HashMap.getD_empty]
  rfl

/-- Present the loan's primary buffer as the sole stream input. -/
theorem start_env (f : Func) (xs args : List Scalar.Word)
    (nodup : (("len(" ++ f.target ++ ")") :: f.params).Nodup) :
    (f.initial xs [] args).env = (Stream.Frame.start [f.target] f.params [xs] args).env := by
  simpa [Stream.Frame.start] using f.start_env_readers xs [] args (by simpa using nodup)

end Lorenz.Loan.Func
