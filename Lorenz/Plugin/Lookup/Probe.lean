import Lorenz.Plugin.Lookup.Credit

/-!
# Observing every shorter lookup and publication trace

Fix the readers, scalar arguments and deterministic lookup snapshot.
Fund the whole request and refuse every publication. This exposes every
reachable destination as well as every lookup in order. The same receipt
determines what a smaller call grant or any other publication host sees.

The observation concerns source receipts. Private buffers, target costs
and changes to the lookup binding require separate checks.
-/
namespace Lorenz.Plugin.Lookup
open Scalar

/-- If the next query is unfunded, stop before asking the host. A
missing or interrupted reply on the last paid query remains visible. -/
private def truncate (r : Scan (List Word)) (calls : Nat) : Scan (List Word) :=
  if calls < r.queries.length then ⟨r.queries.take calls,.stop .exhausted⟩ else r

private theorem truncate_step (r : Scan (List Word)) (row : List Word) (q : Query) (n : Nat) :
    truncate ((r.prepend row).record q) (n+1) = ((truncate r n).prepend row).record q := by
  rcases r with ⟨queries,ys|why⟩ <;>
    simp only [truncate,Scan.prepend,Scan.record,List.length_cons,Nat.succ_lt_succ_iff,
      List.take_succ_cons] <;> split <;> rfl

private theorem truncate_rows (s : Spec) (snapshot : Host) (xs : List Word)
    (n full calls : Nat) (enough : n ≤ full) :
    truncate (rows s snapshot n xs full) calls = rows s snapshot n xs calls := by
  induction n generalizing xs full calls with
  | zero => simp [truncate,rows]
  | succ n ih =>
    cases full with
    | zero => omega
    | succ q =>
      cases calls with
      | zero =>
        simp only [rows]
        split <;> simp [truncate,Scan.record]
      | succ k =>
        simp only [rows]
        split
        · simp [truncate]
        · simp [truncate]
        · rw [truncate_step,ih _ q k (Nat.le_of_succ_le_succ enough)]

private theorem truncate_fill (s : Spec) (snapshot : Host) (xs : List Word)
    (full calls : Nat) (enough : s.limit ≤ full) :
    truncate (fill s snapshot xs full) calls = fill s snapshot xs calls := by
  unfold fill
  split
  · rename_i valid
    exact truncate_rows _ _ _ _ _ _ (Nat.le_trans valid.2 enough)
  · simp [truncate]

/-- Acceptance would hide any later destinations. A refusal at every
port reveals all the names, including duplicates. -/
def refuse : Delivery.Host := fun _ _ => .refuse

private theorem every_port (ps : Ports) (xs : List Word) (n : Nat)
    (enough : ps.count ≤ n) :
    Delivery.finish ps (.offer xs) n refuse =
      ⟨some 3,some xs,ps.names.map fun p => ⟨p,.refuse⟩⟩ := by
  rcases ps with ⟨first,rest⟩
  unfold Ports.count at enough
  induction rest generalizing first n with
  | nil =>
    cases n with
    | zero => simp at enough
    | succ m => rfl
  | cons x rest ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp at enough
      | succ k =>
        have next := ih (k+1) x (by simpa using enough)
        change (⟨(Delivery.finish ⟨x,rest⟩ (.offer xs) (k+1) refuse).status,some xs,
          ⟨first,.refuse⟩ :: (Delivery.finish ⟨x,rest⟩ (.offer xs) (k+1) refuse).attempts⟩
          : Delivery.Receipt) = _
        rw [next]
        rfl

/-- Reuse a fully funded refusal trace with a new credit grant and
publication host. The lookup snapshot and query order remain fixed. -/
def Receipt.replay (r : Receipt) (calls : Nat) (host : Delivery.Host) : Receipt :=
  if calls < r.queries.length then stopped .exhausted (r.queries.take calls)
  else
    match r.publication.sent, r.publication.attempts.map Delivery.Attempt.port with
    | some xs, p :: ps =>
      ⟨r.queries, Delivery.finish ⟨p,ps⟩ (.offer xs) (calls - r.queries.length) host⟩
    | _,_ => r

private theorem replay_after (ports : Ports) (t : Pipeline) (rs : Stream.Readers)
    (args : List Word) (r : Scan (List Word)) (n calls : Nat) (host : Delivery.Host)
    (enough : r.queries.length + ports.count ≤ n) :
    (after ports t rs args n refuse r).replay calls host =
      after ports t rs args calls host (truncate r calls) := by
  rcases r with ⟨queries,ys|why⟩
  · have paid : ports.count ≤ n - queries.length := by simp only at enough; omega
    by_cases low : calls < queries.length
    · simp [Receipt.replay,after,truncate,low]
    simp only [Receipt.replay,after,truncate,Scan.remaining,send,low,↓reduceIte]
    cases t.offer (ys :: rs) args with
    | none => rfl
    | some xs => simp [every_port ports xs _ paid,Ports.names,Function.comp_def]
  · by_cases low : calls < queries.length <;> simp [Receipt.replay,after,truncate,stopped,low]

private theorem replay_action (s : Spec) (ports : Ports) (c : Pipeline)
    (rs : Stream.Readers) (args : List Word) (n calls : Nat)
    (snapshot : Host) (host : Delivery.Host) (enough : s.calls ports ≤ n) :
    (action s ports c rs args n snapshot refuse).replay calls host =
      action s ports c rs args calls snapshot host := by
  cases c with
  | last _ => simp [action,Receipt.replay,stopped]
  | more e t =>
    simp only [action]
    split
    · simp [Receipt.replay,stopped]
    · rename_i xs _
      have space := Nat.le_trans (Nat.add_le_add_right (fill_bounded s snapshot xs n)
        ports.count) enough
      rw [replay_after _ _ _ _ _ _ _ _ space,
        truncate_fill _ _ _ _ _ (Nat.le_trans (Nat.le_add_right ..) enough)]

private theorem full_after (ports : Ports) (t : Pipeline) (rs : Stream.Readers)
    (args : List Word) (r : Scan (List Word)) (n m : Nat)
    (hn : r.queries.length + ports.count ≤ n) (hm : r.queries.length + ports.count ≤ m) :
    after ports t rs args n refuse r ≠ denied ∧
    after ports t rs args n refuse r = after ports t rs args m refuse r := by
  rcases r with ⟨queries,ys|why⟩
  · have paid : ports.count ≤ n - queries.length := by simp only at hn; omega
    have paid' : ports.count ≤ m - queries.length := by simp only at hm; omega
    simp only [after,Scan.remaining,send]
    cases t.offer (ys :: rs) args with
    | none => simp [denied,Delivery.finish]
    | some xs => simp [every_port ports xs _ paid,every_port ports xs _ paid',denied]
  · cases why <;> simp [denied,after,stopped,Stop.status]

private theorem full_action (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
    (args : List Word) (snapshot : Host) (n m : Nat)
    (hn : s.calls ports ≤ n) (hm : s.calls ports ≤ m) :
    action s ports c rs args n snapshot refuse ≠ denied ∧
    action s ports c rs args n snapshot refuse = action s ports c rs args m snapshot refuse := by
  cases c with
  | last _ => simp [action,denied,stopped,Stop.status]
  | more e t =>
    simp only [action]
    split
    · simp [denied,stopped,Stop.status]
    · rename_i xs _
      unfold Spec.calls at hn hm
      have cap := fill_bounded s snapshot xs n
      rw [← truncate_fill s snapshot xs n m (by omega),truncate,ite_eq_right (by omega)]
      exact full_after _ _ _ _ _ _ _ (by omega) (by omega)

variable (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
  (args : List Word) (snapshot : Host)

/-- This many credits suffice to expose every reachable call. Use the
maximum for the actual parameter values and input lengths, even where
the deployment supports much larger messages. -/
def probeCalls := (s.forRequest c (sizes rs) args).calls ports

/-- One receipt for a supplied grant determines every shorter or longer
credit grant and all ordered publication replies. The right-hand side
does not call `snapshot` again. -/
theorem replay_run (b : Budget) (n : Nat) (enough : probeCalls s ports c rs args ≤ n)
    (calls : Nat) (host : Delivery.Host) :
    (run s ports c rs args b n snapshot refuse).replay calls host =
      run s ports c rs args b calls snapshot host := by
  rw [← run_at s ports c rs args b n snapshot refuse args (.inr rfl),
    ← run_at s ports c rs args b calls snapshot host args (.inr rfl)]
  unfold run
  split
  · exact replay_action _ _ _ _ _ _ _ _ _ enough
  · simp [Receipt.replay,denied]

private theorem full_run {b : Budget} {n m : Nat}
    (hn : probeCalls s ports c rs args ≤ n) (hm : probeCalls s ports c rs args ≤ m)
    (gate : c.admitted (sizes rs) args b) :
    run s ports c rs args b n snapshot refuse ≠ denied ∧
    run s ports c rs args b n snapshot refuse = run s ports c rs args b m snapshot refuse := by
  rw [← run_at s ports c rs args b n snapshot refuse args (.inr rfl),
    ← run_at s ports c rs args b m snapshot refuse args (.inr rfl)]
  simp only [run,gate,↓reduceIte]
  exact full_action _ _ _ _ _ _ _ _ hn hm

def probe (b : Budget) : Receipt :=
  run s ports c rs args b (probeCalls s ports c rs args) snapshot refuse

private theorem probe_full (b : Budget) (n : Nat) (hn : probeCalls s ports c rs args ≤ n) :
    (probe s ports c rs args snapshot b ≠ denied ↔ c.admitted (sizes rs) args b = true) ∧
    probe s ports c rs args snapshot b = run s ports c rs args b n snapshot refuse := by
  cases gate : c.admitted (sizes rs) args b with
  | true =>
    exact ⟨iff_of_true (full_run s ports c rs args snapshot (Nat.le_refl _) hn gate).1 rfl,
      (full_run s ports c rs args snapshot (Nat.le_refl _) hn gate).2⟩
  | false => simp [probe,run,gate]

theorem probe_admitted (b : Budget) :
    probe s ports c rs args snapshot b ≠ denied ↔ c.admitted (sizes rs) args b = true :=
  (probe_full s ports c rs args snapshot b _ (Nat.le_refl _)).1

/-- When the input shape exceeds a capacity, no grant can buy a run.
In that case different printed prices are unobservable in receipts. -/
def observation : Option (Budget × Receipt) :=
  if Within (sizes rs) c.limit c.caps then
    let q := c.quote (sizes rs) args
    some (q,probe s ports c rs args snapshot q)
  else none

/-- Predict the receipt with no access to the inputs, the host table
or the code. Only publication can depend on the new host. -/
def predict (obs : Option (Budget × Receipt)) (b : Budget) (calls : Nat)
    (host : Delivery.Host) : Receipt :=
  match obs with
  | none => denied
  | some (q,r) =>
    if q.steps ≤ b.steps ∧ q.cells ≤ b.cells ∧ q.frames ≤ b.frames
    then r.replay calls host
    else denied

theorem predict_observation (b : Budget) (calls : Nat) (host : Delivery.Host) :
    predict (observation s ports c rs args snapshot) b calls host =
      run s ports c rs args b calls snapshot host := by
  unfold observation
  split
  · rename_i within
    simp only [predict,probe,replay_run _ _ _ _ _ _ _ _ (Nat.le_refl _)]
    simp [run,Pipeline.admitted,within]
  · rename_i outside
    simp [run,Pipeline.admitted,predict,outside]

variable (t : Spec) (dest : Ports) (d : Pipeline)

/-- The common credit grant in a direct comparison may be the larger of
the two request-specific prices. Each side can instead use its own. -/
theorem probe_iff (b : Budget) :
    probe s ports c rs args snapshot b = probe t dest d rs args snapshot b ↔
    ∀ calls host, run s ports c rs args b calls snapshot host =
      run t dest d rs args b calls snapshot host := by
  constructor
  · intro eq calls host
    have transfer := congrArg (fun r : Receipt => r.replay calls host) eq
    simpa only [probe,replay_run _ _ _ _ _ _ _ _ (Nat.le_refl _)] using transfer
  · intro eq
    let n := max (probeCalls s ports c rs args) (probeCalls t dest d rs args)
    rw [(probe_full s ports c rs args snapshot b n (Nat.le_max_left ..)).2,
      (probe_full t dest d rs args snapshot b n (Nat.le_max_right ..)).2]
    exact eq _ _

private theorem transfer (h :
    probe s ports c rs args snapshot (c.quote (sizes rs) args) =
      probe t dest d rs args snapshot (c.quote (sizes rs) args))
    (ok : Within (sizes rs) c.limit c.caps) :
    d.admitted (sizes rs) args (c.quote (sizes rs) args) = true := by
  rw [← probe_admitted t dest d rs args snapshot,← h,probe_admitted]
  exact (c.admitted_iff ..).mpr ⟨ok,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

private theorem observed (hc :
    probe s ports c rs args snapshot (c.quote (sizes rs) args) =
      probe t dest d rs args snapshot (c.quote (sizes rs) args)) (hd :
    probe s ports c rs args snapshot (d.quote (sizes rs) args) =
      probe t dest d rs args snapshot (d.quote (sizes rs) args)) :
    observation s ports c rs args snapshot = observation t dest d rs args snapshot := by
  unfold observation
  by_cases ok : Within (sizes rs) c.limit c.caps
  · obtain ⟨right,p,q,r⟩ := (d.admitted_iff ..).mp
      (transfer s ports c rs args snapshot t dest d hc ok)
    obtain ⟨_,u,v,w⟩ := (c.admitted_iff ..).mp
      (transfer t dest d rs args snapshot s ports c hd.symm right)
    have prices : c.quote (sizes rs) args = d.quote (sizes rs) args := by
      cases a : c.quote (sizes rs) args
      cases b : d.quote (sizes rs) args
      simp only [a,b] at p q r u v w
      exact Budget.mk.injEq .. |>.mpr ⟨Nat.le_antisymm u p,Nat.le_antisymm v q,Nat.le_antisymm w r⟩
    rw [ite_eq_left ok,ite_eq_left right]
    dsimp only
    rw [prices,hd]
  · have outside : ¬Within (sizes rs) d.limit d.caps := by
      intro right
      exact ok ((c.admitted_iff ..).mp (transfer t dest d rs args snapshot s ports c hd.symm right)).1
    simp [ok,outside]

/-- Checking both admission thresholds covers all grants. A single
large grant can hide a changed denial at the smaller threshold. -/
theorem quotes_iff :
    (∀ b calls host, run s ports c rs args b calls snapshot host =
      run t dest d rs args b calls snapshot host) ↔
    probe s ports c rs args snapshot (c.quote (sizes rs) args) =
      probe t dest d rs args snapshot (c.quote (sizes rs) args) ∧
    probe s ports c rs args snapshot (d.quote (sizes rs) args) =
      probe t dest d rs args snapshot (d.quote (sizes rs) args) := by
  constructor
  · intro same
    exact ⟨(probe_iff ..).mpr (same _),(probe_iff ..).mpr (same _)⟩
  · rintro ⟨hc,hd⟩ b calls host
    rw [← predict_observation,← predict_observation,
      observed s ports c rs args snapshot t dest d hc hd]

/-- A single fully funded refusal trace and its quote on each side
decide agreement on all grants at this fixed input and lookup snapshot.
This includes missing or interrupted queries, quota exhaustion, order
and values of imports, published words and every publication reply. -/
theorem observation_iff :
    observation s ports c rs args snapshot = observation t dest d rs args snapshot ↔
    ∀ b calls host, run s ports c rs args b calls snapshot host =
      run t dest d rs args b calls snapshot host := by
  constructor
  · intro h b calls host
    rw [← predict_observation,← predict_observation,h]
  · intro h
    exact observed s ports c rs args snapshot t dest d ((probe_iff ..).mpr (h _))
      ((probe_iff ..).mpr (h _))

end Lorenz.Plugin.Lookup
