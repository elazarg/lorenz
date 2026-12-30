import Lorenz.Loan.Measured.Init
import Lorenz.Stream.Measured.Checkpoint
import Lorenz.Stream.Measured.Instrument

/-!
# Initialize one measured stream pass

Bind the reader length and scalar parameters in private slots, then clear
the work and width counters. Keep the caller's output and checkpoint.
-/
namespace Lorenz.Stream.Measured
open Scalar Fold
open Loan.Measured (load load_shape load_exec fetch tally Safe safeName
  safeName_ne_slot safeName_ne_tally slot_ne_tally)

theorem safeName_ne_width {k : String} (h : safeName k) : k ≠ width := by
  intro eq
  simp [eq,width,safeName] at h

private def bindings (f : Func) (args : List Expr) : List (String × Expr) :=
  f.params.zip args ++ [("len(" ++ f.readers.headD "" ++ ")",.var "len(input)")]

def init (f : Func) (args : List Expr) : Block :=
  .seq (load (bindings f args))
    (.seq (.step (.assign tally (.lit 0))) (.step (.assign width (.lit 0))))

theorem init_exits (f : Func) (args : List Expr) : (init f args).exits = false := by
  simp [init,Block.exits,(load_shape _).2]

theorem init_appends (f : Func) (args : List Expr) : (init f args).appends = true := by
  simp [init,Block.appends,(load_shape _).1]

theorem init_exec (f : Func) (args : List Expr) (xs : List Word) (s : Frame)
    (one : f.readers.length = 1) (safe : ∀ e ∈ args, Safe e)
    (empty : fetch s.env = fun _ => 0) (len : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) :
    let t := exec [xs] (init f args) s
    fetch t.env = (f.start [xs] (args.map (·.eval s.env))).env ∧
    t.env tally = 0 ∧ t.env "$width" = 0 ∧ t.output = s.output ∧ t.stopped = false ∧
    t.sink.mark = s.sink.mark ∧ ∀ k, safeName k → t.env k = s.env k := by
  have valid : ∀ p ∈ bindings f args, Safe p.2 := by
    intro p mem
    rcases List.mem_append.mp mem with arg | last
    · exact safe _ (List.of_mem_zip arg).2
    · obtain rfl := List.mem_singleton.mp last
      change safeName "len(input)" = true
      decide
  obtain ⟨vals,out,keep⟩ := load_exec [xs] _ s empty valid
  let u := exec [xs] (load (bindings f args)) s
  have loaded : fetch u.env = (f.start [xs] (args.map (·.eval s.env))).env := by
    obtain ⟨reader,rs⟩ := List.length_eq_one_iff.mp one
    unfold u
    rw [vals]
    simp [Func.start,Frame.start,bindings,rs,List.zip_map_right,Expr.eval,Expr.run,len]
    rfl
  have clear : exec [xs] (init f args) s = (u.write tally 0).write width 0 := by
    simp only [init,exec_seq,(load_shape _).2,Block.exits,Bool.false_and,
      Bool.false_eq_true,ite_false,exec_step,Act.apply]
    rfl
  refine ⟨?_,?_,?_,?_,(init f args).running_of_no_exit [xs] s 0 live (init_exits ..),
    (init f args).mark_eq [xs] s 0 (init_appends ..),?_⟩
  · rw [clear,← loaded]
    funext k
    simp [fetch,Frame.env_write]
  · rw [clear]
    simp [Frame.env_write,tally,width]
  · rw [clear]
    simp [Frame.env_write,width]
  · rw [clear]
    exact out
  · intro k h
    rw [clear,Frame.env_write,ite_eq_right (safeName_ne_width h),
      Frame.env_write,ite_eq_right (safeName_ne_tally h)]
    exact keep k (safeName_ne_slot h)

end Lorenz.Stream.Measured
