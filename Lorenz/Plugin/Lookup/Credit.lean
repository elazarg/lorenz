import Lorenz.Plugin.Lookup.Meter

/-! Lookup and publication share one Calls balance. The terminal service
receives the remainder after all attempted queries have been paid. -/
namespace Lorenz.Plugin.Lookup
open Scalar

private structure Funded (s : Spec) (ports : Ports) (calls : Nat) (r : Receipt) : Prop where
  paid : r.queries.length ≤ calls
  bounded : r.queries.length ≤ s.limit
  residual : r.publication.spent ≤ calls - r.queries.length
  attempts : r.publication.spent ≤ ports.count
  reserve : r.publication.extraSteps ≤ ports.reserve

private theorem silent {s : Spec} {ports : Ports} {calls : Nat}
    {qs : List Query} (paid : qs.length ≤ calls) (bounded : qs.length ≤ s.limit)
    (status : Option Nat) : Funded s ports calls ⟨qs,status,none,[]⟩ := by
  refine ⟨paid,bounded,Nat.zero_le _,Nat.zero_le _,?_⟩
  simp [Delivery.Receipt.extraSteps,Delivery.Receipt.spent]

variable (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
  (args : List Word) (b : Budget) (calls : Nat) (lookup : Host) (host : Delivery.Host)

private theorem funded : Funded s ports calls (run s ports c rs args b calls lookup host) := by
  unfold run
  split
  · cases c with
    | last _ => exact silent (Nat.zero_le _) (Nat.zero_le _) _
    | more e t =>
      simp only [action]
      split
      · exact silent (Nat.zero_le _) (Nat.zero_le _) _
      rename_i xs _
      have paid := fill_paid s lookup xs calls
      have bounded := fill_bounded s lookup xs calls
      unfold after
      split
      · exact silent paid bounded _
      · exact ⟨paid,bounded,Delivery.spent_le_calls _ _ _ _,Delivery.spent_le_count _ _ _ _,
          Delivery.extraSteps_le _ _ _ _⟩
  · exact silent (Nat.zero_le _) (Nat.zero_le _) _

theorem publication_paid :
    (run s ports c rs args b calls lookup host).publication.spent ≤
      calls - (run s ports c rs args b calls lookup host).queries.length :=
  (funded s ports c rs args b calls lookup host).residual

theorem spent_le_calls :
    (run s ports c rs args b calls lookup host).spent ≤ calls := by
  have h := funded s ports c rs args b calls lookup host
  have paid := h.paid
  have residual := h.residual
  unfold Receipt.spent
  omega

theorem spent_le_count :
    (run s ports c rs args b calls lookup host).spent ≤ s.calls ports := by
  have h := funded s ports c rs args b calls lookup host
  exact Nat.add_le_add h.bounded h.attempts

/-- The producer's proved width also bounds the number of requests
the guest could make. Restricting the query allowance to that many
whole records preserves every result and every attempted operation. -/
theorem run_at (priced : List Word) (agree : priced = [] ∨ priced = args) :
    run (s.forRequest c (sizes rs) priced) ports c rs args b calls lookup host =
      run s ports c rs args b calls lookup host := by
  unfold run
  split
  · cases c with
    | last _ => rfl
    | more e t =>
      let left := rs.take e.provider.readers.length
      let words := args.take e.provider.params.length
      have high : (e.provider.run left words).1.length ≤ e.handoffWidth (sizes left) priced := by
        simp only [Stream.Func.run,Stream.Frame.output,List.length_reverse,Stream.Sink.length_eq]
        apply Nat.le_trans (Stream.Sink.bounded _)
        rcases agree with h | h <;> rw [h]
        · rw [e.handoffWidth_empty]
          exact (e.pass_priced left words).2
        · exact (e.handoff_priced left args).2
      simp only [left,words,sizes,List.map_take] at high
      simp only [action,Entry.offer,Spec.forRequest,Pipeline.cut,Pipeline.first,sizes]
      split
      · rfl
      · rename_i ys eq
        split at eq <;> cases eq
        rw [fill_at s lookup calls high]
  · rfl

theorem spent_le_at (priced : List Word) (agree : priced = [] ∨ priced = args) :
    (run s ports c rs args b calls lookup host).spent ≤
      (s.forRequest c (sizes rs) priced).calls ports := by
  rw [← run_at s ports c rs args b calls lookup host priced agree]
  exact spent_le_count ..

theorem extraSteps_le :
    (run s ports c rs args b calls lookup host).publication.extraSteps ≤ ports.reserve :=
  (funded s ports c rs args b calls lookup host).reserve

theorem extraOps_le :
    (run s ports c rs args b calls lookup host).publication.extraOps ≤ ports.overhead := by
  have h := extraSteps_le s ports c rs args b calls lookup host
  unfold Delivery.Receipt.extraOps Ports.overhead
  unfold Ports.reserve at h
  omega

theorem conserved :
    (run s ports c rs args b calls lookup host).remaining calls +
      (run s ports c rs args b calls lookup host).spent = calls :=
  Nat.sub_add_cancel (spent_le_calls s ports c rs args b calls lookup host)

theorem split_paid :
    let r := run s ports c rs args b calls lookup host
    (⟨calls⟩ : Store.Quota "Calls").split r.spent = .inl (⟨r.remaining calls⟩,⟨r.spent⟩) := by
  simp [Store.Quota.split,spent_le_calls,Receipt.remaining]

/-- Taking the two shares in order leaves the same balance as paying once. -/
theorem split_stages :
    let r := run s ports c rs args b calls lookup host
    let left : Store.Quota "Calls" := ⟨calls - r.queries.length⟩
    (⟨calls⟩ : Store.Quota "Calls").split r.queries.length = .inl (left,⟨r.queries.length⟩) ∧
    left.split r.publication.spent = .inl (⟨r.remaining calls⟩,⟨r.publication.spent⟩) := by
  have h := funded s ports c rs args b calls lookup host
  simp [Store.Quota.split,h.paid,h.residual,Receipt.remaining,Receipt.spent,Nat.sub_sub]

private theorem send_iff {t : Pipeline} {rs : Stream.Readers} {args ys out : List Word}
    {ports : Ports} {calls : Nat} {host : Delivery.Host} :
    (Delivery.finish ports (send t rs args ys) calls host).sent = some out ↔
      0 < calls ∧ t.offer (ys :: rs) args = some out := by
  rw [Delivery.sent_eq]
  unfold send
  cases t.offer (ys :: rs) args <;> simp

/-- A packet reaches a port exactly when admission, producer, lookup
and consumer all succeed and at least one credit remains. The port's
response can still be refusal or interruption. -/
theorem sent_iff {out : List Word} :
    (run s ports c rs args b calls lookup host).publication.sent = some out ↔
      c.admitted (sizes rs) args b = true ∧
      ∃ e t xs ys, c = .more e t ∧
        e.offer (rs.take e.provider.readers.length) (args.take e.provider.params.length) = some xs ∧
        (fill s lookup xs calls).result = .done ys ∧
        xs.length / s.stride < calls ∧
        t.offer (ys :: rs.drop e.provider.readers.length)
          (args.drop e.provider.params.length) = some out := by
  constructor
  · intro sent
    unfold run at sent
    split at sent
    · rename_i admitted
      cases c with
      | last _ => contradiction
      | more e t =>
        simp only [action] at sent
        split at sent
        · contradiction
        rename_i xs produced
        unfold after at sent
        split at sent
        · contradiction
        rename_i ys done
        obtain ⟨left,offered⟩ := send_iff.mp sent
        refine ⟨admitted,e,t,xs,ys,rfl,produced,done,?_,offered⟩
        rw [Scan.remaining,fill_count done] at left
        omega
    · contradiction
  · rintro ⟨admitted,e,t,xs,ys,rfl,produced,done,lt,offered⟩
    simp only [run,admitted,↓reduceIte,action,produced,after,done,send_iff,Scan.remaining,
      fill_count done]
    exact ⟨Nat.sub_pos_of_lt lt,offered⟩

theorem publication_complete {out : List Word}
    (h : (run s ports c rs args b calls lookup host).publication.sent = some out) :
    AllFound (run s ports c rs args b calls lookup host).queries ∧
    (run s ports c rs args b calls lookup host).queries.length < calls := by
  obtain ⟨admitted,e,t,xs,ys,rfl,produced,done,lt,_⟩ :=
    (sent_iff s ports c rs args b calls lookup host).mp h
  simp only [run,admitted,↓reduceIte,action,produced,after,done,fill_count done]
  exact ⟨fill_found done,lt⟩

end Lorenz.Plugin.Lookup
