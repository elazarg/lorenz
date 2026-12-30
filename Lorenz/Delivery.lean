import Lorenz.Borrow

/-! Delivery for the complete two-pass stream command, including the
checked width conversion, reservation, repeated evaluation and write. -/
namespace Lorenz.Named
open Static Store

variable {xs : Fields} (f : Stream.Func) (key : String) (rs : List (Reader xs))
  (args : Scalar.Args) (b : Buffer) (v : Value xs) (limit space : Nat)

/-- The observable append payload and the optional result word. -/
def emission : List Word × Word :=
  f.run (inputs rs v) (arguments xs key args b v)

abbrev StreamResult (xs : Fields) := Sum (Word × Buffer × Value xs) (Buffer × Value xs)

def streamResult : StreamResult xs :=
  ((stream f xs key rs args limit).code.run sem (b,v) space).1

private def planCode : Prog Op (Buffer × Value xs)
    (Sum ((Buffer × Word) × Value xs) (Buffer × Value xs)) :=
  (plan f xs key rs args limit).code

private theorem plan_run :
    (planCode f key rs args limit).run sem (b,v) space =
    let w := (emission f key rs args b v).1.length
    ((if w ≤ limit ∧ w < 2^32 then .inl ((b,BitVec.ofNat 32 w),v) else .inr (b,v) :
      Sum ((Buffer × Word) × Value xs) (Buffer × Value xs)),
      Usage.tick (args.cost + (f.pass (inputs rs v) (arguments xs key args b v)).2.steps.peak)) := by
  rw [← Usage.tick_seq]
  rfl

private theorem commit_run (p : Pending) :
    ((commit f xs key rs args).code.run sem (p,v) space).1 =
    let r := emission f key rs args p.buf v
    (r.2, write p (fun i => r.1.toArray[i]?.getD 0), v) := by
  rfl

private theorem write_exact (p : Pending) (words : List Word) (h : p.width = words.length) :
    (write p (fun i => words.toArray[i]?.getD 0)).data = p.buf.data ++ words := by
  simp only [write, h]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

private def attempt (writeCode : Prog Op (Pending × Value xs) (Word × Buffer × Value xs))
    (limit : Nat) : Prog Op ((Buffer × Word) × Value xs) (StreamResult xs) :=
  .seq (.first (.prim (.request limit))) (.seq .dist (.branch (.seq writeCode .inl) .inr))

private def assembled : Prog Op (Buffer × Value xs) (StreamResult xs) :=
  .call (.seq (planCode f key rs args limit)
    (.branch (attempt (commit f xs key rs args).code limit) .inr))

private theorem plan_quiet :
    (planCode f key rs args limit).history sem observe (b,v) space = [] := rfl

/-- Equal planning decisions give equal results, charges and reservation
events. Accepted widths reach both allocators unchanged. -/
theorem stream_trace_eq_of_iff (other : Nat)
    (agree : let w := (emission f key rs args b v).1.length
      w ≤ limit ∧ w < 2^32 ↔ w ≤ other ∧ w < 2^32) :
    (stream f xs key rs args limit).code.trace sem observe (b,v) space =
      (stream f xs key rs args other).code.trace sem observe (b,v) space := by
  change (assembled f key rs args limit).trace sem observe (b,v) space =
    (assembled f key rs args other).trace sem observe (b,v) space
  rw [Prog.trace_eq, Prog.trace_eq]
  have orig := plan_run f key rs args b v limit space
  have alt := plan_run f key rs args b v other space
  simp only [← agree] at alt
  by_cases hw : (emission f key rs args b v).1.length ≤ limit ∧
      (emission f key rs args b v).1.length < 2^32
  · simp only [ite_eq_left hw] at orig alt
    simp only [assembled, attempt, Prog.run, Prog.thenRun, Prog.history, plan_quiet, orig, alt,
      Sum.elim_inl, sem, observe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.min_eq_left hw.1, Nat.min_eq_left (agree.mp hw).1]
  · simp only [ite_eq_right hw] at orig alt
    simp only [assembled, Prog.run, Prog.thenRun, Prog.history, plan_quiet, orig, alt, Sum.elim_inr]

/-- Lowering a call with a tighter public width preserves the exact result,
charges and reservation events, including a refusal's shortfall. -/
theorem streamLimit_trace :
    (stream f xs key rs args (streamLimit f rs limit)).code.trace sem observe (b,v) space =
      (stream f xs key rs args limit).code.trace sem observe (b,v) space :=
  stream_trace_eq_of_iff f key rs args b v _ space _
    (and_congr (streamLimit_iff f rs v (arguments xs key args b v) limit) Iff.rfl)

/-- A bound on the input packet covers every reader, including aliases.
A size-specific reservation price can therefore retain the source limit. -/
theorem stream_min_trace {n w : Nat} (size : (Packet xs).measure.size (b,v) ≤ n)
    (width : f.width n ≤ w) :
    (stream f xs key rs args limit).code.trace sem observe (b,v) space =
      (stream f xs key rs args (min limit w)).code.trace sem observe (b,v) space := by
  apply stream_trace_eq_of_iff
  have small : (layout xs).measure.size v ≤ n := Nat.le_trans (Nat.le_add_left ..) size
  have fits : (emission f key rs args b v).1.length ≤ w :=
    Nat.le_trans (f.bounded _ (arguments xs key args b v) n
      (fun r h => Nat.le_trans (inputs_bound rs v r h) small)) width
  simp only [Nat.le_min, fits, and_true]

theorem stream_min_run {n w : Nat} (size : (Packet xs).measure.size (b,v) ≤ n)
    (width : f.width n ≤ w) :
    (stream f xs key rs args limit).code.run sem (b,v) space =
      (stream f xs key rs args (min limit w)).code.run sem (b,v) space := by
  have eq := stream_min_trace f key rs args b v limit space size width
  change (assembled f key rs args limit).trace sem observe (b,v) space =
    (assembled f key rs args (min limit w)).trace sem observe (b,v) space at eq
  rw [Prog.trace_eq, Prog.trace_eq] at eq
  exact (Prod.mk.inj eq).1

private theorem run_plan :
    streamResult f key rs args b v limit space =
    let w := (emission f key rs args b v).1.length
    if w ≤ limit ∧ w < 2^32 then
      (b.reserve w space).elim
        (fun p => .inl ((commit f xs key rs args).code.run sem (p,v) 0).1)
        (fun out => .inr (out,v))
    else .inr (b,v) := by
  change ((assembled f key rs args limit).run sem (b,v) space).1 = _
  have hp := plan_run f key rs args b v limit space
  by_cases hw : (emission f key rs args b v).1.length ≤ limit ∧
      (emission f key rs args b v).1.length < 2^32
  · simp only [ite_eq_left hw] at hp ⊢
    simp only [assembled, Prog.run, Prog.thenRun, hp,
      Usage.tick, Demand.remaining, Demand.zero, Int.sub_zero, Int.toNat_natCast]
    let w := (emission f key rs args b v).1.length
    change ((attempt (xs := xs) (commit f xs key rs args).code limit).run sem
      ((b,BitVec.ofNat 32 w),v) space).1 = _
    simp only [w, attempt, Prog.run, Prog.thenRun, sem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.min_eq_left hw.1]
    cases b.reserve (emission f key rs args b v).1.length space <;>
      simp only [Sum.elim_inl, Sum.elim_inr, commit_run]
    rename_i p
    exact congrArg Sum.inl (commit_run f key rs args v _ p)
  · simp only [ite_eq_right hw] at hp ⊢
    simp only [assembled, Prog.run, Prog.thenRun, hp, Sum.elim_inr]

/-- Exactly the three preconditions for a stream to append. A zero-width
append needs no fresh backing block. -/
def CanAppend (b : Buffer) (limit space width : Nat) : Prop :=
  width ≤ limit ∧ width < 2^32 ∧ b.required width ≤ space

def Appended (b : Buffer) (v : Value xs) (plan : List Word × Word)
    (r : StreamResult xs) : Prop :=
  ∃ out : Buffer, r = .inl (plan.2, out, v) ∧ out.data = b.data ++ plan.1

/-- Either the whole planned list is appended and the planned word returned,
or the entire original packet survives. The criterion decides which. -/
theorem stream_delivery :
    let e := emission f key rs args b v
    let r := streamResult f key rs args b v limit space
    (CanAppend b limit space e.1.length → Appended b v e r) ∧
    (¬ CanAppend b limit space e.1.length → r = .inr (b,v)) := by
  rw [run_plan]
  let e := emission f key rs args b v
  constructor
  · rintro ⟨hl,hw,hs⟩
    obtain ⟨p,hp⟩ := (b.ready_iff e.1.length space).mpr hs
    obtain ⟨hd,hn,_⟩ := Buffer.ready_spec hp
    have he : emission f key rs args p.buf v = e := by
      simp only [emission, arguments, hd, e]
    simp only [e] at hp
    simp only [ite_eq_left (And.intro hl hw), hp, Sum.elim_inl, commit_run, he, Appended]
    refine ⟨_, rfl, ?_⟩
    rw [write_exact _ _ hn, hd]
  · intro h
    by_cases hw : e.1.length ≤ limit ∧ e.1.length < 2^32
    · have low : space < b.required e.1.length :=
        Nat.lt_of_not_ge (fun hs => h ⟨hw.1,hw.2,hs⟩)
      have refused := (b.refused_iff e.1.length space b).mpr ⟨rfl,low⟩
      simp only [e] at hw refused
      simp only [ite_eq_left hw, refused, Sum.elim_inr]
    · simp only [e] at hw
      simp only [ite_eq_right hw]

/-- Refusal pays for one planning pass and dispatch. A failed reservation
also spends two steps after its refund. Its gate can still require more
steps up front, but neither refusal touches the packet or occupies cells. -/
theorem stream_declined (n : Nat) {z : Buffer × Value xs}
    (size : (Packet xs).measure.size (b,v) ≤ n)
    (declined : ((stream f xs key rs args limit).code.run sem (b,v) space).1 = .inr z) :
    let u := ((stream f xs key rs args limit).code.run sem (b,v) space).2
    z = (b,v) ∧ u.steps.net ≤ (↑(args.cost + f.work.bill.eval n + 3) : Int) ∧ u.cells = .zero := by
  have delivery := stream_delivery f key rs args b v limit space
  have no : ¬ CanAppend b limit space (emission f key rs args b v).1.length := by
    intro ok
    obtain ⟨out,yes,_⟩ := delivery.1 ok
    change streamResult f key rs args b v limit space = .inr z at declined
    rw [declined] at yes
    contradiction
  refine ⟨Sum.inr.inj (declined.symm.trans (delivery.2 no)),?_⟩
  have small : (layout xs).measure.size v ≤ n := Nat.le_trans (Nat.le_add_left ..) size
  have work : (f.pass (inputs rs v) (arguments xs key args b v)).2.steps.peak ≤
      f.work.bill.eval n :=
    (f.work_bounded _ _ n (fun r h => Nat.le_trans (inputs_bound rs v r h) small)).1.1
  change ((assembled f key rs args limit).run sem (b,v) space).2.steps.net ≤ _ ∧
    ((assembled f key rs args limit).run sem (b,v) space).2.cells = .zero
  have hp := plan_run f key rs args b v limit space
  simp only [assembled,Prog.run,Prog.thenRun]
  rw [hp]
  by_cases hw : (emission f key rs args b v).1.length ≤ limit ∧
      (emission f key rs args b v).1.length < 2^32
  · have low : space < b.required (emission f key rs args b v).1.length :=
      Nat.lt_of_not_ge (fun h => no ⟨hw.1,hw.2,h⟩)
    have refused := (b.refused_iff _ space b).mpr ⟨rfl,low⟩
    simp only [ite_eq_left hw,attempt,Prog.run,Prog.thenRun,Usage.tick,Demand.remaining,
      Demand.zero,Int.sub_zero,Int.toNat_natCast,Sum.elim_inl,sem,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2,Nat.min_eq_left hw.1,refused,Sum.elim_inr]
    simp only [Buffer.required] at low
    split at low
    · omega
    · rename_i needs
      simp [Buffer.reserveUsage,needs,Nat.not_le.mpr low,Usage.invoke,Usage.seq,
        Usage.zero,Demand.seq,Demand.zero,Demand.ofGate]
      omega
  · simp [ite_eq_right hw,Usage.invoke,Usage.seq,Usage.tick,
      Usage.zero,Demand.seq,Demand.zero,Demand.ofGate]
    omega

/-- The result selects the delivery arm exactly when the actual output fits. -/
theorem stream_progress_iff :
    Appended b v (emission f key rs args b v) (streamResult f key rs args b v limit space) ↔
      CanAppend b limit space (emission f key rs args b v).1.length := by
  have h := stream_delivery f key rs args b v limit space
  refine ⟨?_, h.1⟩
  rintro ⟨out, success, _⟩
  apply Classical.byContradiction
  intro denied
  rw [h.2 denied] at success
  contradiction

private theorem required_mono {a c : Nat} (h : a ≤ c) :
    b.required a ≤ b.required c := by
  unfold Buffer.required
  split <;> split <;> omega

/-- A client may use the published width alone, before running the planning
pass or examining the contents of any reader. -/
theorem stream_progress (n : Nat)
    (sizes : ∀ r ∈ inputs rs v, r.length ≤ n)
    (fit : CanAppend b limit space (f.width n)) :
    Appended b v (emission f key rs args b v) (streamResult f key rs args b v limit space) := by
  have h := f.bounded _ (arguments xs key args b v) n sizes
  exact (stream_delivery f key rs args b v limit space).1
    ⟨Nat.le_trans h fit.1, Nat.lt_of_le_of_lt h fit.2.1,
      Nat.le_trans (required_mono b h) fit.2.2⟩

end Lorenz.Named
