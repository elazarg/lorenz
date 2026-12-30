import Lorenz.Owner.Scan
import Lorenz.Loan.Measured.Stream
import Lorenz.Loan.Measured.Init

/-! A stream visit writes the loan's replacement buffer and its exact
step receipt. The public ceiling guarantees that the counter cannot wrap. -/
namespace Lorenz.Owner.Scan
open Scalar Stream.Fold Loan.Measured

variable (q : Scan) (p : Loan.Measured q.func)

def block : Stream.Block :=
  .seq (init q.func q.tail q.args) (p.stream q.tail true)

theorem block_appends : (q.block p).appends = true := by
  simp [block,Stream.Block.appends,init_appends,stream_appends]

theorem block_exits : (q.block p).exits = false := by
  simp [block,Stream.Block.exits,init_exits,stream_exits]

theorem block_exec (xs : List Word) (s : Stream.Frame)
    (len : xs.length ≤ q.limit) (fits : q.ceiling < 2^32)
    (safe : ∀ e ∈ q.args, Safe e) (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length) (live : s.stopped = false) :
    let t := exec [xs] (q.block p) s
    ∃ μ : Rewrite, q.Agrees xs t.env μ ∧
      t.output.reverse = s.output.reverse ++ μ.apply (xs ++ q.tail) ∧
      (∀ k, safeName k → t.env k = s.env k) ∧ t.stopped = false := by
  let args := q.words s.env
  let μ : Rewrite := {
    apply := fun ws => (q.func.run ws [] args).1
    size := fun ws => q.func.length ws [] args }
  let u := exec [xs] (init q.func q.tail q.args) s
  let t := exec [xs] (q.block p) s
  have visit : t = exec [xs] (p.stream q.tail true) u := by
    simp [t,u,block,exec_seq,init_exits]
  obtain ⟨start,out,kept⟩ := init_exec q.func q.tail q.args xs s empty input safe p.distinct
  obtain ⟨_,count,emit,keep⟩ := p.stream_exec q.tail true xs args u start
  rw [← visit] at count emit keep
  have same (k) (h : safeName k) : t.env k = s.env k :=
    (keep k (safeName_ne_tally h) (safeName_ne_slot h)).trans (kept k (safeName_ne_slot h))
  have words_eq : q.words t.env = args :=
    List.map_congr_left fun e mem => safe_eval (e := e) (safe e mem) same
  refine ⟨μ,?_,?_,same,(q.block p).running_of_no_exit [xs] s 0 live (q.block_exits p)⟩
  · have bound : (p.summary (xs ++ q.tail) args).2 ≤ q.ceiling := by
      refine Nat.le_trans (p.summary_le _ _) (q.func.mono ?_)
      rw [List.length_append]
      exact Nat.add_le_add_right len _
    change q.Agrees xs t.env μ
    simp only [Agrees,words_eq]
    refine ⟨Prod.ext rfl (p.result _ _),?_⟩
    rw [p.steps,steps,Quantity.eval_cap,Quantity.eval_read]
    change _ = min (t.env tally).toNat q.ceiling
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fits),
      Nat.min_eq_left bound]
  · change u.output = _ at out
    simpa only [out,ite_true,μ,p.run] using emit

end Lorenz.Owner.Scan
