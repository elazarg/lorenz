import Proofs.Batch

/-!
# A batch budget from its wire length

A complete payment needs two decoded words and each word needs at least
one byte. Count attempted stages, including denials, and charge an
interrupted lookup. Source grants are sequential. The owner's separate
logical grant includes fresh staging of both arrays.
-/
namespace Lorenz.Library.Batch
open Scalar
open Named.Next (Within)

def maxDecoded (b : Nat) := min 512 b
def maxGroups (b : Nat) := maxDecoded b / 2
def maxReport (b : Nat) := 3 * maxGroups b
def maxCalls (b : Nat) := maxGroups b + 3

/-- Each source invocation has a receipt exactly when its predecessor
and length guard enabled it. This includes denied grants, malformed
records and interrupted lookups. -/
theorem attempts (r : Request) (m : MemoryState) :
    let x := run r m
    (x.initial.raw.isSome ↔ r.input.wire.length ≤ 13104) ∧
    (x.initial.report.isSome ↔ ∃ xs, x.initial.decoded = some xs ∧ xs.length ≤ 512) ∧
    (x.reply.isSome ↔ ∃ ys, x.initial.sent = some ys ∧ r.audit.length + ys.length ≤ 4096) := by
  let p := BatchPrefix.run r.input m.input
  refine ⟨?_,?_,?_⟩
  · change (BatchPrefix.unpack r.input m.input).isSome ↔ _
    rw [BatchPrefix.unpack_eq]
    split <;> simp_all
  · change (p.decoded.bind (BatchPrefix.query r.input m.input)).isSome ↔
      ∃ xs, p.decoded = some xs ∧ xs.length ≤ 512
    cases p.decoded with
    | none => simp
    | some xs =>
      by_cases h : xs.length ≤ 512
      · rw [Option.bind_some,BatchPrefix.query,ite_eq_left h,
          Allowance.receipt _ _ _ _ _ _ _ _ _ (by omega) (fun _ => BatchPrefix.staged _ _)]
        simp [h]
      · simp [BatchPrefix.query,h]
  · change (p.sent.bind (append r m.append p)).isSome ↔
      ∃ ys, p.sent = some ys ∧ r.audit.length + ys.length ≤ 4096
    cases p.sent with
    | none => simp
    | some ys =>
      by_cases h : r.audit.length + ys.length ≤ 4096 <;> simp [append_eq,h]

/-- Even five bytes per word cannot fill this input with just 512
words. Still run the decoder to distinguish a malformed wire from a
valid oversized message and charge only its actual callback. -/
theorem tooLong (r : Request) (m : MemoryState) (h : 2560 < r.input.wire.length) :
    (run r m).initial.report = none ∧ (run r m).reply = none ∧ (run r m).spent ≤ 1 := by
  let p := BatchPrefix.run r.input m.input
  have absent : p.report = none := by
    apply Option.not_isSome_iff_eq_none.mp
    intro ran
    obtain ⟨xs,seen,small⟩ := (attempts r m).2.1.mp ran
    have eq := ((BatchPrefix.decoded_iff _ _ _).mp seen).2.2
    have upper := (Varint.Encoder.length xs).2
    rw [← eq,r.input.length] at upper
    omega
  have no : p.sent = none := by rw [BatchPrefix.Receipt.sent,absent]; rfl
  have stop : (run r m).reply = none := by
    change p.sent.bind _ = none
    rw [no]; rfl
  refine ⟨absent,stop,?_⟩
  rw [Receipt.spent,stop]
  change p.spent + 0 ≤ 1
  have events := BatchPrefix.events r.input m.input
  rw [events]
  unfold p at absent no
  simp [BatchPrefix.Receipt.queries,no,absent]
  split <;> decide

/-- A decoder handoff may exceed the policy limit. The guard on the
policy call itself supplies the extra bound. Likewise the report can
be valid even if it would overfill the audit. -/
structure Lengths (b d : Nat) (x : Receipt) : Prop where
  decoded : ∀ {xs}, x.initial.decoded = some xs → xs.length ≤ b
  policy : x.initial.report.isSome → ∃ xs,
    x.initial.decoded = some xs ∧ xs.length ≤ maxDecoded b
  queries : x.initial.queries.length ≤ maxGroups b
  report : ∀ {ys}, x.initial.sent = some ys → ys.length ≤ maxReport b
  append : x.reply.isSome → ∃ ys,
    x.initial.sent = some ys ∧ d + ys.length ≤ 4096 ∧ ys.length ≤ maxReport b

theorem lengths (r : Request) (m : MemoryState) {b : Nat} (wire : r.input.wire.length ≤ b) :
    Lengths b r.audit.length (run r m) := by
  let p := BatchPrefix.run r.input m.input
  have short {xs : List Word} (ok : r.input.words = Varint.encode xs) : xs.length ≤ b := by
    have h := (Varint.Encoder.length xs).1
    rw [← ok,r.input.length] at h
    exact Nat.le_trans h wire
  have decoded {xs} (ok : p.decoded = some xs) : xs.length ≤ b :=
    short ((BatchPrefix.decoded_iff _ _ _).mp ok).2.2
  have report {ys} (sent : p.sent = some ys) : ys.length ≤ maxReport b := by
    obtain ⟨xs,ok⟩ := (BatchPrefix.sent_iff _ _ _).mp sent
    have upper := short ok.2.1
    have cap := ok.2.2.1.1
    have pairs := Allowance.grouped_bound xs
    rw [ok.length.1]
    unfold maxReport maxGroups maxDecoded
    omega
  obtain ⟨_,policy,append⟩ := attempts r m
  refine ⟨decoded,?_,?_,report,?_⟩
  · intro ran
    obtain ⟨xs,seen,small⟩ := policy.mp ran
    exact ⟨xs,seen,Nat.le_min.mpr ⟨small,decoded seen⟩⟩
  · change p.queries.length ≤ maxGroups b
    by_cases empty : p.queries = []
    · simp [empty]
    obtain ⟨xs,_,canonical,_,funded,_,_,_,count⟩ := BatchPrefix.authorized _ _ empty
    have upper := short canonical
    have cap := funded.1
    change 2 * p.queries.length ≤ xs.length at count
    unfold maxGroups maxDecoded
    omega
  · intro ran
    obtain ⟨ys,seen,small⟩ := append.mp ran
    exact ⟨ys,seen,small,report seen⟩

private theorem final_credit (reply : Option Reply) :
    (reply.map BatchAppend.spent).getD 0 ≤ 1 := by
  cases reply <;> simp [BatchAppend.spent]
  split <;> decide

/-- Two private transfers and one terminal offer in addition to queries.
All three cost credit even when their payload is empty. -/
theorem spent_le (r : Request) (m : MemoryState) {b : Nat} (wire : r.input.wire.length ≤ b) :
    (run r m).spent ≤ min r.input.calls.toNat (maxCalls b) := by
  refine Nat.le_min.mpr ⟨(conserved r m).1,?_⟩
  let x := run r m
  have qs : x.initial.queries.length ≤ maxGroups b := (lengths r m wire).queries
  have endFee := final_credit x.reply
  have events : x.initial.spent = (if x.initial.decoded.isSome then 1 else 0)
      + x.initial.queries.length + (if x.initial.sent.isSome then 1 else 0) :=
    BatchPrefix.events r.input m.input
  change x.spent ≤ _
  rw [Receipt.spent,events,maxCalls]
  split <;> split <;> omega

structure Quotes where
  decoder : Budget
  policy : Budget
  transport : Budget
  deriving Repr, DecidableEq

/-- Stage grants are independent. Steps add across calls, while each
call returns its borrowed cells and frame before the next grant. -/
def Quotes.total (q : Quotes) : Budget :=
  ⟨q.decoder.steps + q.policy.steps + q.transport.steps,
    max q.decoder.cells (max q.policy.cells q.transport.cells),
    max q.decoder.frames (max q.policy.frames q.transport.frames)⟩

def Quotes.Covered (q cap : Quotes) : Prop :=
  Within q.decoder cap.decoder ∧ Within q.policy cap.policy ∧ Within q.transport cap.transport

theorem Quotes.Covered.total {q cap : Quotes} (h : q.Covered cap) :
    Within q.total cap.total := by
  simp only [Covered,Within,Quotes.total] at *
  omega

/-- The actual linked quote for each attempted stage. Receipt presence
counts an early denial as an attempt. A skipped stage adds zero to the sum.
The length proof supplies a handoff for each of the last two calls. -/
def quotes (r : Request) (x : Receipt) : Quotes :=
  let zero : Budget := ⟨0,0,0⟩
  ⟨if x.initial.raw.isSome then Varint.decoder.entry.quote [r.input.wire.length] else zero,
   if x.initial.report.isSome then
     Allowance.pipeline.quote [(x.initial.decoded.getD []).length] [r.input.control] else zero,
   if x.reply.isSome then BatchAppend.entry.quote [(x.initial.sent.getD []).length] else zero⟩

/-- Reserve by byte count only. Lookup work is priced on the policy's
published scratch width, while the bound on *actual* callbacks uses
the maximum number of distinct payees. -/
def envelope (b : Nat) : Quotes :=
  let m := maxDecoded b
  let t := maxReport b
  ⟨⟨42*b + 13,2*b,1⟩,
   ⟨m * (21*m + 48) + 41 + 4 * min 256 (2*m / 3),5*m,1⟩,
   ⟨3*t + 170,2*t + 8,1⟩⟩

theorem decoder_quote (r : Request) (m : MemoryState)
    (large : 2560 < r.input.wire.length) (fits : r.input.wire.length ≤ 13104) :
    quotes r (run r m) =
      ⟨(envelope r.input.wire.length).decoder,⟨0,0,0⟩,⟨0,0,0⟩⟩ := by
  obtain ⟨a,b,_⟩ := tooLong r m large
  have raw := (attempts r m).1.mpr fits
  simp only [quotes,raw,a,b,Option.isSome_none,ite_true,Bool.false_eq_true,ite_false,
    Varint.price,envelope]
  simp only [Nat.two_mul]

theorem quotes_le (r : Request) (m : MemoryState) {b : Nat} (wire : r.input.wire.length ≤ b) :
    (quotes r (run r m)).Covered (envelope b) := by
  have h := lengths r m wire
  simp only [Quotes.Covered,quotes,envelope]
  refine ⟨?_,?_,?_⟩
  · split <;> simp [Varint.price,Within] <;> omega
  · split
    · rename_i active
      obtain ⟨xs,seen,le⟩ := h.policy active
      have work := Nat.mul_le_mul le (show 21*xs.length + 48 ≤ 21*maxDecoded b + 48 by omega)
      rw [seen,Option.getD_some,Allowance.price]
      simp only [Within]
      omega
    · simp [Within]
  · split
    · rename_i active
      obtain ⟨ys,seen,_,le⟩ := h.append active
      rw [seen,Option.getD_some,BatchAppend.price]
      simp only [Within]
      omega
    · simp [Within]

/-- Uniform source prices and credit bound. No assumptions on the
request's contents, grants, memory, lookup or publication replies. -/
theorem budget (r : Request) (m : MemoryState) {b : Nat} (wire : r.input.wire.length ≤ b) :
    let x := run r m
    let q := quotes r x
    x.spent ≤ min r.input.calls.toNat (maxCalls b) ∧
      q.Covered (envelope b) ∧ Within q.total (envelope b).total := by
  have covered := quotes_le r m wire
  exact ⟨spent_le r m wire,covered,covered.total⟩

/-- The owner's logical grant is separate from the transport's quote.
The zero-length case invokes both passes without a resize. -/
def ownerQuote (d n : Nat) : Budget :=
  ⟨if n = 0 then d+12 else 2*d + 8*n + 12,
    BatchAppend.live d n + BatchAppend.grow d n,2⟩

theorem ownerQuote_iff (d n : Nat) (g : Budget) :
    Within (ownerQuote d n) g ↔ CanWrite d n g := by
  simp only [Within,ownerQuote,CanWrite]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem CanWrite.mono {d n t : Nat} {g : Budget} (h : CanWrite d t g) (le : n ≤ t) :
    CanWrite d n g := by
  by_cases z : n = 0 <;> by_cases w : t = 0 <;>
    simp [CanWrite,BatchAppend.live,BatchAppend.grow,z,w] at * <;> omega

/-- The forecast may use the full report bound or just the room still
available in the audit. A longer report would skip the owner entirely. -/
theorem ownerQuote_covers {d n t : Nat} (le : n ≤ t) : CanWrite d n (ownerQuote d t) :=
  ((ownerQuote_iff ..).mp (Within.refl _)).mono le

theorem owner_enough (r : Request) (m : MemoryState) {b : Nat} (wire : r.input.wire.length ≤ b)
    (h : CanWrite r.audit.length (maxReport b) r.owner.budget) {ys : List Word}
    (sent : (run r m).initial.sent = some ys) :
    CanWrite r.audit.length ys.length r.owner.budget :=
  h.mono ((lengths r m wire).report sent)

end Lorenz.Library.Batch
