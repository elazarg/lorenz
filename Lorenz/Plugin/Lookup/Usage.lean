import Lorenz.Plugin.Lookup.Meter

/-!
# Source resources for a lookup between passes

An invalid producer triggers no lookup. A stopped lookup counts the
producer's scratch peak and skips the consumer. A complete
lookup changes values in place, so the suffix can reuse the ordinary
pipeline proof at the same intermediate length.
-/
namespace Lorenz.Plugin.Lookup
open Scalar

/-- The first split and invocation are already in the pipeline quote.
Only fallback delivery needs the payload to determine the actual fee. -/
private def finishing (ports : Ports) (t : Pipeline) (rs : Stream.Readers)
    (args ys : List Word) (calls : Nat) (host : Delivery.Host) (valid : Bool) : Nat :=
  if !valid then 0 else if calls = 0 then 1 else if ports.rest.isEmpty then 2
  else 2 + (Delivery.finish ports (send t rs args ys) calls host).extraSteps

/-- Executed steps and peak live scratch, excluding borrowed readers. -/
private def actual (s : Spec) (ports : Ports) (e : Entry) (t : Pipeline)
    (rs : Stream.Readers) (args : List Word) (calls : Nat) (lookup : Host)
    (host : Delivery.Host) : Nat × Nat :=
  let k := e.provider.readers.length
  let n := e.provider.params.length
  let r := e.provider.pass (rs.take k) (args.take n)
  let work := r.2.steps.peak + 2
  let high := r.1.sink.high
  if r.1.env "$result" = 0 then (work,high) else
  let q := fill s lookup r.1.output.reverse calls
  match q.result with
  | .stop _ => (work + q.steps,high)
  | .done ys =>
    let rest := rs.drop k
    let words := args.drop n
    let p := t.passes (ys :: rest) words
    let fee := finishing ports t rest words ys (q.remaining calls) host p.valid
    (work + q.steps + p.work.steps.peak + fee, (Pipeline.Scratch.prepend high p.scratch).peak)

private def charged (steps cells : Nat) : Usage :=
  ⟨.ofGate steps 0,.ofGate cells cells,.ofGate 1 1⟩

/-- As in `run`, the supplied pipeline already includes both reserves. -/
def usage (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
    (args : List Word) (b : Budget) (calls : Nat) (lookup : Host) (host : Delivery.Host) : Usage :=
  if c.admitted (sizes rs) args b then
    match c with
    | .last _ => .zero
    | .more e t =>
      let a := actual s ports e t rs args calls lookup host
      charged a.1 ((sizes rs).sum + a.2)
  else .zero

/-- Recomputing the offered payload is unnecessary on invalid, unfunded
or single-port requests. The fee still matches the ordered receipt. -/
private theorem finishing_eq (ports : Ports) (t : Pipeline) (rs : Stream.Readers)
    (args ys : List Word) (calls : Nat) (host : Delivery.Host) :
    finishing ports t rs args ys calls host (t.passes (ys :: rs) args).valid =
      (if (t.offer (ys :: rs) args).isSome then (if 0 < calls then 2 else 1) else 0) +
      (Delivery.finish ports (send t rs args ys) calls host).extraSteps := by
  rw [Pipeline.passes_valid]
  unfold finishing send
  cases t.offer (ys :: rs) args with
  | none => rfl
  | some xs =>
    cases calls with
    | zero => rfl
    | succ n =>
      cases h : ports.rest with
      | nil =>
        have le := Delivery.extraSteps_le ports (.offer xs) (n+1) host
        simp [Ports.reserve,h] at le
        simp [le]
      | cons => rfl

private theorem finishing_le (ports : Ports) (t : Pipeline) (rs : Stream.Readers)
    (args ys : List Word) (calls : Nat) (host : Delivery.Host) :
    finishing ports t rs args ys calls host (t.passes (ys :: rs) args).valid ≤
      2 + ports.reserve := by
  rw [finishing_eq]
  refine Nat.add_le_add ?_ (Delivery.extraSteps_le ..)
  split
  · split <;> decide
  · decide

private theorem actual_le (s : Spec) (ports : Ports) (e : Entry) (t : Pipeline)
    (rs : Stream.Readers) (args : List Word) (calls : Nat) (lookup : Host) (host : Delivery.Host)
    (priced : e.transfer = some s.cost) :
    let q := (Pipeline.more e t).quote (sizes rs) args
    let a := actual s ports e t rs args calls lookup host
    a.1 ≤ q.steps + ports.reserve ∧ (sizes rs).sum + a.2 ≤ q.cells := by
  let k := e.provider.readers.length
  let words := args.drop e.provider.params.length
  let r := e.provider.pass (rs.take k) (args.take e.provider.params.length)
  let width := e.handoffWidth ((sizes rs).take k) args
  let tail := t.amounts (width :: (sizes rs).drop k) words
  let scan := fill s lookup r.1.output.reverse calls
  obtain ⟨work,room⟩ := e.handoff_priced (rs.take k) args
  simp only [sizes,List.map_take] at work room
  have first : r.2.steps.peak ≤ e.provider.costAt ((sizes rs).take k) := work.1.1
  have high : r.1.sink.high ≤ width := room
  have covered := Nat.le_trans high (Pipeline.Scratch.prepend width tail.2).fit
  have bounded : r.1.output.reverse.length ≤ width := by
    rw [List.length_reverse,Stream.Frame.output,Stream.Sink.length_eq]
    exact Nat.le_trans r.1.sink.bounded high
  have query : scan.steps ≤ e.transferSteps width := by
    rw [Entry.transferSteps,priced]
    exact steps_at s lookup calls bounded
  dsimp only [scan,r,k,width] at first query
  simp only [actual,Pipeline.quote,Pipeline.stages,Pipeline.amounts]
  split
  · exact ⟨by omega,Nat.add_le_add_left covered _⟩
  · split
    · exact ⟨by omega,Nat.add_le_add_left covered _⟩
    · rename_i ys ok
      let rest := ys :: rs.drop k
      have length : ys.length ≤ width := by rw [fill_length ok]; exact bounded
      obtain ⟨steps,scratch⟩ := t.passes_priced rest words
      have mono := t.amounts_mono ((sizes rs).drop k) words length
      simp only [rest,sizes,List.map_cons,List.map_drop] at steps scratch
      have cost : (t.passes rest words).work.steps.peak ≤ tail.1 + 2 * t.stages :=
        Nat.le_trans steps.1.1 (Nat.add_le_add_right mono.1 _)
      have peak := Pipeline.Scratch.prepend_mono high (scratch.trans mono.2)
      have fee := finishing_le ports t (rs.drop k) words ys (scan.remaining calls) host
      dsimp only [tail,width,rest,words,k,r,scan] at cost fee
      exact ⟨by omega,Nat.add_le_add_left peak.2 _⟩

private theorem charged_le {m n x y : Nat} (work : m ≤ n) (room : x ≤ y) :
    (charged m x).Le (charged n y) := by
  simp only [charged,Usage.Le,Demand.Le,Demand.ofGate]
  omega

variable (s : Spec) (ports : Ports) (source : Pipeline) (rs : Stream.Readers)
  (args : List Word) (b : Budget) (calls : Nat) (lookup : Host) (host : Delivery.Host)

/-- Reserve both the shape-dependent lookup work and the possible fallback
deliveries before admission. Every reply sequence fits the raised quote. -/
theorem usage_bounded :
    let c := price s ports source
    let q := c.quote (sizes rs) args
    let u := usage s ports c rs args b calls lookup host
    u.Le ⟨.ofGate q.steps 0,.ofGate q.cells q.cells,.ofGate q.frames q.frames⟩ ∧ u.Fits b := by
  intro c q u
  by_cases gate : c.admitted (sizes rs) args b = true
  · have le : u.Le (charged q.steps q.cells) := by
      simp only [u,usage,gate,ite_true]
      dsimp only [q,c,price]
      rw [Delivery.quote_pipeline]
      cases source with
      | last =>
        simp only [Delivery.raisePipeline,charged,Usage.zero,Usage.Le,Demand.Le,
          Demand.zero,Demand.ofGate]
        omega
      | more e t =>
        obtain ⟨work,space⟩ := actual_le s ports {e with transfer := some s.cost} t
          rs args calls lookup host rfl
        exact charged_le work space
    refine ⟨le,Usage.Fits.mono ?_ le⟩
    exact ((c.admitted_iff _ _ _).mp gate).2
  · simp [u,usage,gate,Usage.zero,Usage.Le,Usage.Fits,Demand.Le,Demand.zero,Demand.ofGate]

/-- Borrowed readers, scratch and the frame return even if lookup stops.
Only the actual steps are consumed. -/
theorem usage_balance :
    let u := usage s ports source rs args b calls lookup host
    u.Valid ∧ u.remaining b = ⟨b.steps - u.steps.peak,b.cells,b.frames⟩ := by
  unfold usage
  split
  · cases source <;> simp only [Usage.zero,charged,Usage.Valid,Usage.remaining,Demand.Valid,
      Demand.remaining,Demand.ofGate,Demand.zero,Budget.mk.injEq] <;> omega
  · simp [Usage.remaining,Usage.zero,Demand.remaining,Demand.zero,Usage.Valid,Demand.Valid]

/-- The charged steps decompose at the same two decisions as `run`.
Only the terminal receipt can incur fees for fallback ports. -/
theorem steps_eq (e : Entry) (t : Pipeline)
    (gate : (Pipeline.more e t).admitted (sizes rs) args b = true) :
    let left := rs.take e.provider.readers.length
    let ws := args.take e.provider.params.length
    let fee := match e.offer left ws with
      | none => 0
      | some xs =>
        let q := fill s lookup xs calls
        q.steps + match q.result with
        | .stop _ => 0
        | .done ys =>
          let rest := ys :: rs.drop e.provider.readers.length
          let words := args.drop e.provider.params.length
          (t.passes rest words).work.steps.peak +
            if (t.offer rest words).isSome then (if 0 < q.remaining calls then 2 else 1) else 0
    (usage s ports (.more e t) rs args b calls lookup host).steps.peak =
      (e.provider.pass left ws).2.steps.peak + 2 + fee +
        (run s ports (.more e t) rs args b calls lookup host).publication.extraSteps := by
  simp only [usage,run,gate,ite_true,actual,charged,Demand.ofGate,action,Entry.offer,
    Stream.Func.run,bne_iff_ne,ne_eq,ite_not]
  split
  · rfl
  · simp only [after]
    split <;> rename_i _ h <;> rw [h]
    · simp [stopped,Delivery.Receipt.extraSteps,Delivery.Receipt.spent]
    · simp only [finishing_eq,Nat.add_assoc]

theorem usage_denied (gate : source.admitted (sizes rs) args b = false) :
    usage s ports source rs args b calls lookup host = .zero ∧
    run s ports source rs args b calls lookup host = denied := by
  simp [usage,run,gate]

end Lorenz.Plugin.Lookup
