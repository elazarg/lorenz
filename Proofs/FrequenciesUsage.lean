import Proofs.Frequencies

/-! Exact source charges after admission. A rejected batch pays for
all queries in both implementations. Only successful lookups occupy
the indexed version's final scratch. -/
namespace Lorenz.Library.Frequencies
open Plugin Lorenz.Stream Lorenz.Stream.Fold Scalar

private theorem probe (xs indexes : List Word) :
    Visit [xs,indexes] "i" Gather.visit (fun _ _ (_ : Unit) => True)
      (fun _ _ => ()) (fun _ => 5) := by
  intro f u i _
  cases hit : xs[i.toNat]? <;>
    simp [exec,cost,Gather.visit,Block.code,Block.exits,guardRunning,Prog.run,Prog.thenRun,
      sem,Test.choose,readAt,Act.apply,Expr.eval,Expr.run,Frame.env_write,cursors_write,hit] <;> rfl

theorem gather_work (xs indexes : List Word) :
    (Gather.deployed.entry.provider.pass [xs,indexes] []).2 = Usage.tick (6*indexes.length+7) := by
  let rs := [xs,indexes]
  let f := Gather.deployed.entry.provider.start rs []
  let s := f.write "bad" 0
  have gas := (fold_cost (probe xs indexes) rfl 1 s (a := ()) trivial).2.2
  have loops : (indexes.map fun _ => 1 + 5).sum = 6*indexes.length := by
    clear gas
    induction indexes with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  rw [show readAt [xs,indexes] 1 = indexes from rfl,loops] at gas
  rw [Func.pass,Gather.checked]
  change cost rs Gather.body f = _
  rw [Gather.body,cost_seq _ (.seq _ (.scan _ _)) _ _ (by rfl),
    cost_seq _ (.seq .skip (.step _)) _ _ (by rfl)]
  change ((Usage.tick 2).seq (cost rs (.scan (.each 1 "i") Gather.visit) s)).seq (.tick 4) = _
  rw [gas,Usage.tick_seq,Usage.tick_seq]
  congr 1
  omega

def settlement (events indexes : List Word) (credits : Nat) : Nat :=
  if valid events indexes then if 0 < credits then 2 else 1 else 0

theorem scan_usage (events indexes : List Word) (b : Budget) (credits : Nat)
    (paid : Funded scanPrice events.length indexes.length b) :
    let u := scan.usage [events,indexes] [] b credits
    let space := events.length + 2*indexes.length
    u.cells = .ofGate space space ∧
      u.steps.net = ↑(7 + (indexes.map (rescanFee events)).sum + settlement events indexes credits) := by
  have small := Nat.lt_of_le_of_lt paid.1.1 (show 8064 < 2^32 by decide)
  have gate : scan.admitted (sizes [events,indexes]) b = true := (scan_admitted ..).mpr paid
  constructor
  · rw [Entry.cells_eq _ _ _ _ _ gate,rescan_peak _ _ small]
    simp [sizes,Nat.two_mul,Nat.add_assoc]
  · obtain ⟨_,flagged⟩ := Prod.mk.inj (rescan events indexes small).1
    rw [Entry.step_debit _ _ _ _ _ (fun _ => true) gate,flagged,(rescan events indexes small).2,
      scan_run,(calls ..).1]
    simp only [and_iff_right paid]
    cases ok : valid events indexes <;> by_cases enough : 0 < credits <;>
      simp [Usage.tick,Demand.ofGate,settlement,flag,enough,ok] <;> omega

private theorem indexed_work (events indexes : List Word) :
    (indexed.pipeline.passes [events,indexes] []).work.steps.net =
      ↑(13*events.length + 6*indexes.length + 17) := by
  obtain ⟨data,ok⟩ := Prod.mk.inj (Histogram.run events)
  have cut : indexed.first.provider.readers.length = 1 := layout.cut
  simp only [Pipeline.passes,cut,List.take_succ_cons,List.drop_succ_cons,
    List.take_zero,List.drop_zero,List.take_nil,List.drop_nil]
  rw [layout.first,layout.last]
  simp [data,ok,Histogram.work,gather_work,Usage.seq,Usage.invoke,Usage.tick,Demand.seq,Demand.ofGate]
  omega

theorem indexed_usage (events indexes : List Word) (b : Budget) (credits : Nat)
    (paid : Funded indexedPrice events.length indexes.length b) :
    let u := indexed.usage [events,indexes] [] b credits
    let space := 2*events.length + indexes.length + (hits events indexes).length
    u.cells = .ofGate space space ∧
      u.steps.net = ↑(13*events.length + 6*indexes.length + 17 + settlement events indexes credits) := by
  have small := Nat.lt_of_le_of_lt paid.1.1 (show 8064 < 2^32 by decide)
  have gate : indexed.admitted (sizes [events,indexes]) b = true := (indexed_admitted ..).mpr paid
  constructor
  · obtain ⟨data,ok⟩ := Prod.mk.inj (Histogram.run events)
    rw [Chain.cells_eq _ _ _ _ _ gate]
    simp [layout.cut,layout.splitAt,layout.first,layout.last,Histogram.peak,Gather.peak,
      data,ok,gather_values _ _ small,payload,sizes,Nat.two_mul,Nat.add_assoc,Nat.add_left_comm]
  · have offer : (indexed.pipeline.offer [events,indexes] []).isSome = valid events indexes := by
      have cut : indexed.first.provider.readers.length = 1 := layout.cut
      simp only [Pipeline.offer,cut,List.take_succ_cons,List.drop_succ_cons,
        List.take_zero,List.drop_zero,List.take_nil,List.drop_nil,Entry.offer]
      cases ok : valid events indexes <;>
        simp [layout.first,Histogram.run,gather_run _ _ small,flag,ok]
    have debit := Pipeline.step_debit indexed.pipeline [events,indexes] [] b credits
      (fun _ => true) (by rw [Chain.pipeline,Pipeline.admitted_two]; exact gate)
    rw [indexed_work,offer,Chain.pipeline,Pipeline.usage_two,Pipeline.run_two,indexed_run,
      (calls ..).1] at debit
    simp only [and_iff_right paid] at debit
    rw [debit]
    cases ok : valid events indexes <;> by_cases enough : 0 < credits <;>
      simp [settlement,enough,ok] <;> omega

end Lorenz.Library.Frequencies
