import Lorenz.Owner.Emission
import Lorenz.Stream.Coalesce
import Lorenz.Stream.Measured.Init
import Lorenz.Stream.Measured.Same

/-!
# Run an allocating pass into pending storage

Keep the measured cost, width, result and emitted words together. The
published bounds justify both word counters. The caller decides whether
to commit this segment or restore the checkpoint.
-/
namespace Lorenz.Owner.Emission
open Scalar Stream.Fold
open Loan.Measured (fetch slot tally Safe safeName safe_eval safeName_ne_tally safeName_ne_slot)
open Stream.Measured (init init_exits init_appends init_exec instrument instrument_exits
  instrument_exec safeName_ne_width)

private structure Pass (q : Emission) (limit : Nat) (lift : Bool) where
  body : Stream.Block
  measured : instrument q.func.body lift = some body
  appends : body.appends = true
  closed : q.func.body.exits = false
  one : q.func.readers.length = 1
  covered : limit ≤ q.limit
  clock : q.func.cost q.limit < 2^32
  room : q.func.width q.limit < 2^32
  safe : ∀ e ∈ q.args, Safe e

private def pass? (q : Emission) (limit : Nat) (lift : Bool) : Option (Pass q limit lift) := do
  if h : q.func.body.exits = false ∧ q.func.readers.length = 1 ∧ limit ≤ q.limit ∧
      q.func.cost q.limit < 2^32 ∧ q.func.width q.limit < 2^32 ∧ q.args.all Safe then
    let ⟨closed,one,covered,clock,room,safe⟩ := h
    match measured : instrument q.func.body lift with
    | none => none
    | some b =>
      if appends : b.appends then
        some ⟨b,measured,appends,closed,one,covered,clock,room,List.all_eq_true.mp safe⟩
      else none
  else none

private def setup (lift : Bool) (b : Stream.Block) :=
  if lift then Stream.Prefix.optimize Stream.Prefix.coalesce b else b

private theorem setup_exec (lift : Bool) (b : Stream.Block) (rs : Stream.Readers) (s : Stream.Frame) :
    exec rs (setup lift b) s = exec rs b s := by
  unfold setup
  split
  · exact Stream.Prefix.optimize_exec _ Stream.Prefix.coalesce_ok _ _ _
  · rfl

def speculate (q : Emission) (limit : Nat) (lift : Bool) : Option Stream.Block :=
  (pass? q limit lift).map fun p => setup lift (.seq (init q.func q.args) p.body)

theorem speculate_appends {q : Emission} {limit : Nat} {code : Stream.Block} {lift : Bool}
    (ok : q.speculate limit lift = some code) : code.appends = true := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  cases lift <;> simp [setup,Stream.Prefix.optimize_appends,Stream.Block.appends,init_appends,p.appends]

theorem speculate_exits {q : Emission} {limit : Nat} {code : Stream.Block} {lift : Bool}
    (ok : q.speculate limit lift = some code) : code.exits = false := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  cases lift <;> simp [setup,Stream.Prefix.optimize_exits,Stream.Block.exits,init_exits,instrument_exits p.measured,p.closed]

theorem speculate_ok (q : Emission) {limit : Nat} {code : Stream.Block} {lift : Bool}
    (ok : q.speculate limit lift = some code) (xs : List Word) (s : Stream.Frame)
    (len : xs.length ≤ limit) (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length) (live : s.stopped = false)
    (start : s.output = []) :
    let t := exec [xs] code s
    ∃ μ : Rewrite, q.Agrees xs t.env μ ∧ t.output.reverse = μ.output t.env ∧
      (∀ k, safeName k → t.env k = s.env k) ∧ t.stopped = false ∧ t.sink.mark = s.sink.mark ∧
      q.steps.eval t.env = (t.env tally).toNat := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  let args := q.words s.env
  let u := exec [xs] (init q.func q.args) s
  let t := exec [xs] p.body u
  rw [setup_exec]
  simp only [exec_seq,init_exits,Bool.false_and,Bool.false_eq_true,ite_false]
  obtain ⟨vars,zero,blank,out,active,checkpoint,kept⟩ :=
    init_exec q.func q.args xs s p.one p.safe empty input live
  obtain ⟨emit,result,count,amount,running,mark,keep⟩ :=
    instrument_exec q.func p.measured p.closed xs args u (out.trans start) active vars zero blank
      ((kept "len(input)" (by decide)).trans input)
  have same (k : String) (h : safeName k) : t.env k = s.env k :=
    (keep k (safeName_ne_tally h) (safeName_ne_width h) (safeName_ne_slot h)).trans (kept k h)
  have words_eq : q.words t.env = args :=
    List.map_congr_left fun e mem => safe_eval (e := e) (p.safe e mem) same
  have short : ∀ ws ∈ [xs], ws.length ≤ q.limit := by simpa using Nat.le_trans len p.covered
  have clock : (q.func.pass [xs] args).2.steps.peak ≤ q.func.cost q.limit :=
    (q.func.work_bounded [xs] args q.limit short).1.1
  let data := (q.func.run [xs] args).1
  have room : data.length ≤ q.func.width q.limit := q.func.bounded [xs] args q.limit short
  have size : (t.env "$width").toNat = data.length := by
    change t.env "$width" = BitVec.ofNat 32 data.length at amount
    rw [amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room p.room)]
  let μ : Rewrite := { Rewrite.keep with read := fun i => data[i]?.getD 0 }
  have tape : μ.output t.env = data := by
    rw [Rewrite.output,size]
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [μ,List.getElem?_eq_getElem hi]
  have charged : (t.env tally).toNat = (q.func.pass [xs] args).2.steps.peak := by
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt clock p.clock)]
  have exactSteps : q.steps.eval t.env = (t.env tally).toNat := by
    rw [steps,Quantity.eval_cap,Quantity.eval_read]
    change min (t.env tally).toNat (q.func.cost q.limit) = _
    rw [charged,Nat.min_eq_left clock]
  refine ⟨μ,?_,emit.trans tape.symm,same,running,mark.trans checkpoint,exactSteps⟩
  change q.Agrees xs t.env μ
  simp only [Agrees,words_eq,tape]
  refine ⟨Prod.ext rfl result.symm,?_,?_⟩
  · exact (exactSteps.trans charged).symm
  · rw [width,Quantity.eval_cap,Quantity.eval_read]
    change min (t.env "$width").toNat (q.func.width q.limit) = _
    rw [size,Nat.min_eq_left room]

/-- Compare the entire pass and its arguments. Equal output on its own
would allow a differently priced retry. Published ceilings may differ. -/
def reuses (q r : Emission) (limit : Nat) :=
  decide (limit ≤ r.limit) && Stream.Measured.sameArgs q.args r.args &&
    Stream.Measured.samePass q.func r.func

theorem reuses_ok {q r : Emission} {xs : List Word} {v : Env} {μ : Rewrite}
    {limit : Nat} (same : q.reuses r limit) (len : xs.length ≤ limit)
    (paid : q.Agrees xs v μ) (charge : q.steps.eval v = (v tally).toNat) :
    r.Agrees xs v μ := by
  simp only [reuses,Bool.and_eq_true,decide_eq_true_eq] at same
  have args : q.words v = r.words v := Stream.Measured.sameArgs_ok same.1.2 v
  have eq := Stream.Measured.samePass_ok same.2 [xs] (q.words v)
  rw [args] at eq
  obtain ⟨data,meter,_⟩ := paid
  rw [Stream.Func.run,args,eq,← Stream.Func.run] at data
  rw [args,eq,charge] at meter
  have short : ∀ ws ∈ [xs], ws.length ≤ r.limit := by simpa using Nat.le_trans len same.1.1
  refine ⟨data,?_,?_⟩
  · have bound : (r.func.pass [xs] (r.words v)).2.steps.peak ≤ r.func.cost r.limit :=
      (r.func.work_bounded [xs] _ r.limit short).1.1
    rw [steps,Quantity.eval_cap,Quantity.eval_read]
    change _ = min (v tally).toNat _
    rw [← meter,Nat.min_eq_left bound]
  · have bound := r.func.bounded [xs] (r.words v) r.limit short
    rw [data] at bound
    change (μ.output v).length ≤ _ at bound
    rw [width,Quantity.eval_cap,Quantity.eval_read]
    change min (v "$width").toNat _ = _
    rw [← μ.output_length,Nat.min_eq_left bound]

end Lorenz.Owner.Emission
